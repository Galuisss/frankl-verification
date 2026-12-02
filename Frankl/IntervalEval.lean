import Frankl.FastLog
import Frankl.CertificateIntervals
import LeanCert.Core.IntervalDyadic
import LeanCert.Core.IntervalRat.Transcendental

namespace Frankl.Numerics
open LeanCert.Core IntervalRat

/-- An unevaluable interval expression has the entire real line as its enclosure. -/
abbrev Box := Option IntervalRat

namespace Box
def Holds (I : Box) (x : ℝ) : Prop := match I with
  | none => True
  | some R => x ∈ R

def endpoints (a b : ℚ) : Box := if hab : a ≤ b then some ⟨a,b,hab⟩ else none

theorem holds_endpoints {a b : ℚ} {x : ℝ} (h : (a:ℝ) ≤ x ∧ x ≤ (b:ℝ)) :
    (endpoints a b).Holds x := by
  simp [endpoints,Rat.cast_le.mp (h.1.trans h.2),Holds,h]

def point (q : ℚ) : Box := some (IntervalRat.singleton q)
theorem holds_point (q : ℚ) : (point q).Holds (q:ℝ) := mem_singleton _

def lift₂ (op : IntervalRat → IntervalRat → IntervalRat) (I J : Box) : Box :=
  return op (←I) (←J)

def plus := lift₂ IntervalRat.add
def minus := lift₂ IntervalRat.sub
def times := lift₂ IntervalRat.mul

theorem lift₂_sound {op : IntervalRat → IntervalRat → IntervalRat} {f : ℝ → ℝ → ℝ}
    (h : ∀ {I J : IntervalRat} {x y : ℝ}, x ∈ I → y ∈ J → f x y ∈ op I J)
    {I J : Box} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) : (lift₂ op I J).Holds (f x y) := by
  cases I <;> cases J <;> first | trivial | exact h hx hy

theorem Holds.plus {I J : Box} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) :
    (plus I J).Holds (x+y) := lift₂_sound (fun hx hy => mem_add hx hy) hx hy
theorem Holds.minus {I J : Box} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) :
    (minus I J).Holds (x-y) := lift₂_sound (fun hx hy => mem_sub hx hy) hx hy
theorem Holds.times {I J : Box} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) :
    (times I J).Holds (x*y) := lift₂_sound (fun hx hy => mem_mul hx hy) hx hy

def inverse (I : Box) : Box := do
  let R ← I
  if 0 < R.lo then endpoints (1/R.hi) (1/R.lo) else none

theorem Holds.inverse {I : Box} {x : ℝ} (hx : I.Holds x) : (inverse I).Holds x⁻¹ := by
  cases I with
  | none => trivial
  | some R =>
    change x ∈ R at hx
    change Holds (if 0 < R.lo then endpoints (1/R.hi) (1/R.lo) else none) _
    split_ifs with h
    · have hl : (0:ℝ) < R.lo := by exact_mod_cast h
      apply holds_endpoints
      push_cast
      simp only [one_div]
      exact ⟨inv_anti₀ (hl.trans_le hx.1) hx.2,inv_anti₀ hl hx.1⟩
    · trivial

def rounded (I : IntervalRat) : IntervalRat := (IntervalDyadic.ofIntervalRat I (-80)).toIntervalRat
theorem mem_rounded {I : IntervalRat} {x : ℝ} (hx : x ∈ I) : x ∈ rounded I :=
  IntervalDyadic.mem_toIntervalRat.mp (IntervalDyadic.mem_ofIntervalRat hx (-80))

private theorem interval_eq {A B : IntervalRat} (hl : A.lo=B.lo) (hu : A.hi=B.hi) : A=B := by
  cases A;cases B;simp_all

/-- The log endpoints after 80-bit outward rounding, computed with a single
integer division per endpoint. -/
def scaledLog (s q : ℚ) : IntervalRat :=
  ⟨roundedLogEndpoint s q false, roundedLogEndpoint s q true, by
    rw [roundedLogEndpoint_eq,roundedLogEndpoint_eq]
    exact (rounded (scale s (fastLog q))).le⟩

theorem scaledLog_eq (s q : ℚ) : scaledLog s q = rounded (scale s (fastLog q)) := by
  apply interval_eq <;> apply roundedLogEndpoint_eq

theorem scaledLog_one (q : ℚ) : scaledLog 1 q = rounded (fastLog q) := by
  rw [scaledLog_eq]
  congr 1
  apply interval_eq <;> simp [scale]

def logarithm (I : Box) : Box := do
  let R ← I
  if 0 < R.lo then endpoints (scaledLog 1 R.lo).lo (scaledLog 1 R.hi).hi else none

theorem Holds.logarithm {I : Box} {x : ℝ} (hx : I.Holds x) : (logarithm I).Holds (Real.log x) := by
  cases I with
  | none => trivial
  | some R =>
    change x ∈ R at hx
    change Holds (if 0 < R.lo then endpoints (scaledLog 1 R.lo).lo (scaledLog 1 R.hi).hi else none) _
    split_ifs with h
    · rw [scaledLog_one, scaledLog_one]
      have hl : (0:ℝ) < R.lo := by exact_mod_cast h
      apply holds_endpoints
      exact ⟨(mem_rounded (mem_fastLog h 3)).1.trans (Real.log_le_log hl hx.1),
        (Real.log_le_log (hl.trans_le hx.1) hx.2).trans (mem_rounded (mem_fastLog (h.trans_le R.le) 3)).2⟩
    · trivial

def root (I : Box) : Box := do
  let R ← I
  endpoints (sqrtRatLowerPrec (max R.lo 0) 76) (sqrtRatUpperPrec (max R.hi 0) 76)

theorem Holds.root {I : Box} {x : ℝ} (hx : I.Holds x) : (root I).Holds (Real.sqrt x) := by
  cases I with
  | none => trivial
  | some R =>
    apply holds_endpoints
    have h := sqrtRatLowerPrec_le_sqrt (le_max_right R.lo 0) 76
    have h' := sqrt_le_sqrtRatUpperPrec (le_max_right R.hi 0) 76
    push_cast at h h'
    have hs (a : ℝ) : Real.sqrt (max a 0) = Real.sqrt a := by
      rcases le_total a 0 with ha|ha
      · simp [max_eq_right ha, Real.sqrt_eq_zero'.mpr ha]
      · rw [max_eq_left ha]
    rw [hs] at h h'
    exact ⟨h.trans (Real.sqrt_le_sqrt hx.1), (Real.sqrt_le_sqrt hx.2).trans h'⟩

def entPoint (q : ℚ) : IntervalRat :=
  let nml (v : ℚ) := if 0 < v then scaledLog (-v) v else IntervalRat.singleton 0
  nml q |>.add (nml (1-q))

theorem mem_entPoint {q : ℚ} (hq : 0 ≤ q) (hq' : q ≤ 1) : Real.binEntropy (q:ℝ) ∈ entPoint q := by
  have H (v : ℚ) (hv : 0 ≤ v) : Real.negMulLog (v:ℝ) ∈
      (if 0 < v then scaledLog (-v) v else IntervalRat.singleton 0) := by
    split_ifs with h
    · rw [scaledLog_eq]
      simpa [Real.negMulLog] using mem_rounded (mem_scale (-v) (mem_fastLog h 3))
    · have he := le_antisymm (le_of_not_gt h) hv
      simp [he, IntervalRat.mem_def,IntervalRat.singleton]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simpa only [entPoint,Rat.cast_sub,Rat.cast_one] using mem_add (H q hq) (H (1-q) (sub_nonneg.mpr hq'))

def entropy (I : Box) : Box := do
  let R ← I
  let a := max 0 R.lo
  let b := min 1 R.hi
  let left := entPoint a
  let right := entPoint b
  endpoints (min left.lo right.lo)
    (if b < 1/2 then right.hi else if 1/2 < a then left.hi else 693147180561/10^12)

theorem Holds.entropy {I : Box} {x : ℝ} (hx : I.Holds x) (hu : x ∈ Set.Icc (0:ℝ) 1) :
    (entropy I).Holds (Real.binEntropy x) := by
  cases I with
  | none => trivial
  | some R =>
    have hh : Certificate.Encloses (max 0 R.lo) (min 1 R.hi) x := by
      unfold Certificate.Encloses; push_cast; exact ⟨max_le hu.1 hx.1,le_min hu.2 hx.2⟩
    have hab : max 0 R.lo ≤ min 1 R.hi := Rat.cast_le.mp (hh.1.trans hh.2)
    apply holds_endpoints
    exact Certificate.encloses_entropy (le_max_left ..) (min_le_left ..) hh
      (mem_entPoint (le_max_left ..) (hab.trans (min_le_left ..)))
      (mem_entPoint ((le_max_left ..).trans hab) (min_le_left ..)) Certificate.log_two_upper

end Box
end Frankl.Numerics
