import LeanCert.Core.IntervalRat.Taylor
import Frankl.CertificateIntervals

/-! Computable outward enclosures for binary entropy, including both endpoints. -/
namespace Frankl
open LeanCert.Core
namespace Numerics
open IntervalRat
open Frankl.Certificate

/-- At zero the continuous extension of -x log x has value zero. -/
def negMulLogAt (q : ℚ) (depth : ℕ) : IntervalRat :=
  if 0 < q then scale (-q) (logPointComputable q depth) else singleton 0

theorem mem_negMulLogAt {q : ℚ} (hq : 0 ≤ q) (depth : ℕ) :
    Real.negMulLog (q:ℝ) ∈ negMulLogAt q depth := by
  unfold negMulLogAt
  split_ifs with hp
  · simpa [Real.negMulLog] using mem_scale (-q) (mem_logPointComputable hp depth)
  · have hq' : q = 0 := le_antisymm (le_of_not_gt hp) hq
    simp [hq', Real.negMulLog_zero, IntervalRat.mem_def, IntervalRat.singleton]

def entropyAt (q : ℚ) (depth : ℕ) : IntervalRat :=
  add (negMulLogAt q depth) (negMulLogAt (1-q) depth)

theorem mem_entropyAt {q : ℚ} (hq : 0 ≤ q) (hq' : q ≤ 1) (depth : ℕ) :
    Real.binEntropy (q:ℝ) ∈ entropyAt q depth := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simpa only [entropyAt, Rat.cast_sub, Rat.cast_one] using
    mem_add (mem_negMulLogAt hq depth) (mem_negMulLogAt (sub_nonneg.mpr hq') depth)

def entropyBounds (a b : ℚ) (depth : ℕ) : ℚ × ℚ :=
  let left := entropyAt a depth
  let right := entropyAt b depth
  (min left.lo right.lo,
    if b < 1/2 then right.hi else if 1/2 < a then left.hi else 693147180561/10^12)

theorem entropyBounds_sound {a b : ℚ} {x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : Encloses a b x) (depth : ℕ) :
    Encloses (entropyBounds a b depth).1 (entropyBounds a b depth).2 (Real.binEntropy x) := by
  have hab : a ≤ b := Rat.cast_le.mp (hx.1.trans hx.2)
  exact encloses_entropy ha hb hx (mem_entropyAt ha (hab.trans hb) depth)
    (mem_entropyAt (ha.trans hab) hb depth) log_two_upper

/-- A successful bisection traversal proves a statement throughout the closed interval. -/
def checkSplit (accept : ℚ → ℚ → Bool) (a b : ℚ) : ℕ → Bool
  | 0 => accept a b
  | n+1 => accept a b || (checkSplit accept a ((a+b)/2) n && checkSplit accept ((a+b)/2) b n)

theorem checkSplit_sound (accept : ℚ → ℚ → Bool) (P : ℝ → Prop)
    (sound : ∀ a b, accept a b = true → ∀ x, Encloses a b x → P x)
    (a b : ℚ) (n : ℕ) (H : checkSplit accept a b n = true) :
    ∀ x, Encloses a b x → P x := by
  induction n generalizing a b with
  | zero => exact sound _ _ H
  | succ n ih =>
    simp only [checkSplit, Bool.or_eq_true, Bool.and_eq_true] at H
    rcases H with h|⟨h₁,h₂⟩
    · exact sound _ _ h
    · intro x hx
      rcases le_total x (((a+b)/2:ℚ):ℝ) with h|h
      · exact ih _ _ h₁ _ ⟨hx.1,h⟩
      · exact ih _ _ h₂ _ ⟨h,hx.2⟩

end Numerics
end Frankl
