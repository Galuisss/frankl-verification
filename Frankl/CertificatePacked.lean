import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Packed integer dot-product checks. The input bytes become transparent natural literals. -/

namespace Frankl.Certificate

def readSigned (bits : ℕ) (data : ℕ) : ℤ :=
  let raw := data &&& (2^bits-1)
  if raw % 2 = 0 then (raw / 2 : ℕ) else -((raw / 2 : ℕ) : ℤ)-1

def packedCornerSum : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | n+1, coeff, lower, upper =>
      let c := readSigned 64 coeff
      (if 0 ≤ c then c * (lower &&& 4294967295 : ℕ) else c * (upper &&& 4294967295 : ℕ)) +
        packedCornerSum n (coeff >>> 64) (lower >>> 32) (upper >>> 32)

def packedRowSum (coeff row : ℕ) : ℤ :=
  packedCornerSum 11 coeff row (row >>> 352)

/-- Balanced unpacking keeps shifts of large literals proportional to the input size. -/
def packedRows : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, data => [data &&& (2^704-1)]
  | n+2, data =>
      let k := (n+2)/2
      packedRows k (data &&& (2^(704*k)-1)) ++
        packedRows (n+2-k) (data >>> (704*k))
termination_by n => n

/-- Every decoded corner satisfies the integer acceptance inequality. -/
def PackedAccepted (n coeff data : ℕ) (bound : ℤ) : Prop :=
  ∀ row ∈ packedRows n data, bound ≤ packedRowSum coeff row

end Frankl.Certificate

namespace Frankl.Certificate

/-- Balanced records of a chosen bit width. -/
def packedRecords (bits : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, data => [data &&& (2^bits-1)]
  | n+2, data =>
      let k := (n+2)/2
      packedRecords bits k (data &&& (2^(bits*k)-1)) ++
        packedRecords bits (n+2-k) (data >>> (bits*k))
termination_by n => n

def recordFirst (row : ℕ) : ℕ := (row >>> 704) &&& 4294967295

def recordEnd (row : ℕ) : ℕ := (row >>> 736) &&& 4294967295

/-- A successive closed cover of the ordered feature boxes, with a dot bound on every part. -/
def CoverFrom (n coeff : ℕ) (bound : ℤ) : ℕ → List ℕ → Prop
  | left, [] => left = n
  | left, row::rows =>
      recordFirst row = left ∧ left < recordEnd row ∧ recordEnd row ≤ n ∧
        bound ≤ packedRowSum coeff row ∧ CoverFrom n coeff bound (recordEnd row) rows

instance (n coeff : ℕ) (bound : ℤ) (left : ℕ) (rows : List ℕ) :
    Decidable (CoverFrom n coeff bound left rows) := by
  induction rows generalizing left with
  | nil => exact inferInstanceAs (Decidable (left = n))
  | cons row rows ih =>
      exact inferInstanceAs (Decidable
        (recordFirst row = left ∧ left < recordEnd row ∧ recordEnd row ≤ n ∧
          bound ≤ packedRowSum coeff row ∧ CoverFrom n coeff bound (recordEnd row) rows))

/-- Exact packed cover test for one moment cell at one rank. -/
def PackedCoverAccepted (rows coeff data : ℕ) (bound : ℤ) : Prop :=
  CoverFrom 153600 coeff bound 0 (packedRecords 768 rows data)

/-- Every fine feature box is covered by an accepted integer corner inequality. -/
theorem CoverFrom.exists {n coeff : ℕ} {bound : ℤ} {left i : ℕ} {rows : List ℕ}
    (h : CoverFrom n coeff bound left rows) (hli : left ≤ i) (hin : i < n) :
    ∃ row ∈ rows, recordFirst row ≤ i ∧ i < recordEnd row ∧
      bound ≤ packedRowSum coeff row := by
  induction rows generalizing left with
  | nil => simp only [CoverFrom] at h; omega
  | cons row rows ih =>
      rcases h with ⟨hfirst, hlt, hlast, hbound, htail⟩
      by_cases hi : i < recordEnd row
      · exact ⟨row, List.mem_cons_self, by omega, hi, hbound⟩
      · obtain ⟨r, hr, hri, hir, hb⟩ := ih htail (by omega)
        exact ⟨r, List.mem_cons_of_mem _ hr, hri, hir, hb⟩

theorem packedCover_exists {rows coeff data : ℕ} {bound : ℤ}
    (h : PackedCoverAccepted rows coeff data bound) {i : ℕ} (hi : i < 153600) :
    ∃ row ∈ packedRecords 768 rows data,
      recordFirst row ≤ i ∧ i < recordEnd row ∧ bound ≤ packedRowSum coeff row :=
  CoverFrom.exists h (Nat.zero_le _) hi

end Frankl.Certificate

namespace Frankl.Certificate

/-- The six multipliers and two tangencies, scaled by `10⁶`. -/
structure ParameterIntegers where
  mean : ℤ
  entropy : ℤ
  left : ℤ
  right : ℤ
  table : ℤ
  arc : ℤ
  u : ℤ
  v : ℤ
  deriving DecidableEq

def ParameterIntegers.Valid (p : ParameterIntegers) : Prop :=
  p.mean ≤ 2260333 ∧ 0 ≤ p.entropy ∧ 0 ≤ p.left ∧ 0 ≤ p.right ∧
    0 ≤ p.table ∧ 0 ≤ p.arc ∧ p.table+p.arc ≤ 3917801 ∧
      0 ≤ p.u ∧ p.u ≤ 10^6 ∧ 0 ≤ p.v ∧ p.v ≤ 10^6

end Frankl.Certificate
