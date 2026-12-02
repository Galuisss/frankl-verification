import Mathlib.Topology.UniformSpace.CompareReals
import Frankl.ContactBounds
import Frankl.LogFraction
import LeanCert.Core.IntervalDyadic
import LeanCert.Core.IntervalRat.LogReduction
import LeanCert.Core.IntervalRat.Basic

namespace Frankl.Numerics
open LeanCert.Core IntervalRat LogReduction

/-- Lower endpoints of log((j+32)/64), rounded down to a multiple of 10⁻²¹. -/
private def anchorValues : List ℤ := [
  -693147180559945309418, -662375521893191621047, -632522558743510466837, -603535021870258176798,
  -575364144903561854879, -547965170715447412136, -521296923633286087078, -495321437230025429055,
  -470003629245735553651, -445311016655364052637, -421213465076303550586, -397682967666109433031,
  -374693449441410693607, -352220593589352099113, -330241686870576856280, -308735481649613269683,
  -287682072451780927440, -267062785249045246293, -246860077931525797885, -227057450635346084859,
  -207639364778244501616, -188591169807550022359, -169899036795397472901, -151549898127200937841,
  -133531392624522623147, -115831815525121705100, -98440072813252519903, -81345639453952405888,
  -64538521137571171673, -48009219186360607753, -31748698314580301157, -15748356968139168608,
  0, 15504186535965254150, 30771658666753688371, 45809536031294203166,
  60624621816434842580, 75223421237587525698, 89612158689687132619, 103796793681643564826,
  117783035656383454538, 131576357788719272588, 145182009844497897281, 158605030176638584093,
  171850256926659222340, 184922338494011992663, 197825743329919880362, 210564769107349637669,
  223143551314209755766, 235566071312766909077, 247836163904581256780, 259957524436926066972,
  271933715483641758831, 283768173130644598346, 295464212893835876386, 307025035294911862075,
  318453731118534615810, 329753286372467981814, 340926586970593210305, 351976423157178184655,
  362905493689368453137, 373716409793584080821, 384411698910332039734, 394993808240868978106,
  405465108108164381978, 415827895143710965613, 426084395310900063124, 436236766774918070349,
  446287102628419511532, 456237433481587594380, 466089729924599224558, 475845904869963914265,
  485507815781700807801, 495077266797851514597, 504556010752395287058, 513945751102234316801,
  523248143764547836516, 532464798869471843873, 541597282432744371576, 550647117952662279259,
  559615787935422686270, 568504735352668712078, 577315365034823604318, 586049045003578208904,
  594707107746692789514, 603290851438084262340, 611801541105992903529, 620240409751857528851,
  628608659422374137744, 636907462237069231620, 645137961373584701665, 653301272012745638758,
  661398482245365008260, 669430653942629267298, 677398823591806140809, 685304003098919416544,
  693147180559945309417]

private def anchorLo (j : ℕ) : ℚ := (anchorValues[j]?.getD 0 : ℤ)/10^21
private def anchorHi (j : ℕ) : ℚ := ((anchorValues[j]?.getD 0:ℤ)+1)/10^21
private def anchorX (j : ℕ) : ℚ := (Rat.ofInt (Int.ofNat j)+32)/64

/-- The log at 1 is exact; at the other anchors there is strict rounding slack. -/
private theorem anchor_checks :
    ∀ j : Fin 97, j.val ≠ 32 →
      anchorLo j ≤ logCenter (anchorX j) 28-logRadius (anchorX j) 28 ∧
      logCenter (anchorX j) 28+logRadius (anchorX j) 28 ≤ anchorHi j := by
  set_option maxHeartbeats 0 in
  set_option maxRecDepth 10000 in
  decide +kernel

private theorem log_at_anchor (j : Fin 97) :
    (anchorLo j:ℝ) ≤ Real.log (anchorX j:ℝ) ∧ Real.log (anchorX j:ℝ) ≤ (anchorHi j:ℝ) := by
  by_cases he : j.val=32
  · norm_num [anchorLo, anchorHi, anchorX, he, anchorValues]
  · have hp : 0 < anchorX j := by change 0 < ((j.val:ℚ)+32)/64; positivity
    obtain ⟨h₁,h₂⟩ := log_limits (anchorX j) hp 28
    have hc := anchor_checks j he
    exact ⟨(Rat.cast_le.mpr hc.1).trans h₁,h₂.trans (Rat.cast_le.mpr hc.2)⟩

/-- Explicit rational denominator arithmetic for executable checking. -/
private def oddTerms (u : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => oddTerms u n + u^(2*n+1)/Rat.ofInt (Int.ofNat (2*n+1))

private theorem oddTerms_sum (u : ℚ) (n : ℕ) :
    oddTerms u n = ∑ j ∈ Finset.range n, u^(2*j+1)/(2*(j:ℚ)+1) := by
  induction n with
  | zero => simp [oddTerms]
  | succ n ih =>
    rw [oddTerms,Finset.sum_range_succ,ih]
    have h : Rat.ofInt (Int.ofNat (2*n+1)) = ((2*n+1:ℕ):ℚ) := rfl
    rw [h]; push_cast; rfl

private def reducedCenter (q : ℚ) (n : ℕ) := 2*oddTerms ((q-1)/(q+1)) n

private theorem reducedCenter_eq (q : ℚ) (n : ℕ) : reducedCenter q n = logCenter q n := by
  simp only [reducedCenter,logCenter,Certificate.oddLogSum,oddTerms_sum]
/-- A short Taylor evaluation after reduction to a nearby table entry.
All intervals returned by the evaluator have rational endpoints. -/
def fastLog (q : ℚ) (n : ℕ := 3) : IntervalRat :=
  let m := reduceMantissa q
  let j := ⌊64*m⌋₊ - 32
  let r := m/anchorX j
  let v := reducedCenter r n
  let err := |logRadius r n|
  let anchor : IntervalRat := ⟨anchorLo j,anchorHi j,by
    unfold anchorLo anchorHi; push_cast; linarith⟩
  let correction : IntervalRat := ⟨v-err,v+err,by dsimp [err]; linarith [abs_nonneg (logRadius r n)]⟩
  let ln2 : IntervalRat := ⟨anchorLo 96,anchorHi 96,by decide +kernel⟩
  (anchor.add correction).add (scale (reductionExponent q) ln2)

theorem mem_fastLog {q : ℚ} (hq : 0 < q) (n : ℕ) : Real.log (q:ℝ) ∈ fastLog q n := by
  let m := reduceMantissa q
  let j := ⌊64*m⌋₊-32
  have hm := reduced_bounds hq
  have hj : j < 97 := by
    have hu : 64*m < 129 := by dsimp [m]; linarith [hm.2]
    have hu' : ⌊64*m⌋₊ < 129 := (Nat.floor_lt' (by norm_num)).mpr (by exact_mod_cast hu)
    dsimp [j]; omega
  have H := log_at_anchor ⟨j,hj⟩
  have H₂ := log_at_anchor (96 : Fin 97)
  have h₂ : anchorX 96 = 2 := by norm_num [anchorX]
  change _ ≤ Real.log (anchorX 96:ℝ) ∧ Real.log (anchorX 96:ℝ) ≤ _ at H₂
  rw [h₂] at H₂
  let a := anchorX j
  let r := m/a
  have hA : 0 < a := by change 0 < ((j:ℚ)+32)/64; positivity
  have hr : 0 < r := div_pos (reduced_pos hq) hA
  have hL := log_limits r hr n
  have hloc : Real.log (r:ℝ) ∈ (⟨logCenter r n-|logRadius r n|,logCenter r n+|logRadius r n|,
      by linarith [abs_nonneg (logRadius r n)]⟩ : IntervalRat) := by
    simp only [IntervalRat.mem_def, Rat.cast_sub,Rat.cast_add,Rat.cast_abs] at *
    constructor <;> linarith [le_abs_self ((logRadius r n:ℚ):ℝ)]
  have hlog : Real.log (q:ℝ) = (Real.log (a:ℝ)+Real.log (r:ℝ)) + (reductionExponent q:ℝ)*Real.log 2 := by
    rw [log_reduction hq]
    have Hdiv : Real.log (r:ℝ) = Real.log (m:ℝ)-Real.log (a:ℝ) := by
      dsimp [r]
      rw [Rat.cast_div, Real.log_div (by exact_mod_cast (reduced_pos hq).ne') (by exact_mod_cast hA.ne')]
    rw [Hdiv]; dsimp [m]; ring
  rw [hlog]
  unfold fastLog
  simp only [reducedCenter_eq]
  exact mem_add (mem_add (I := ⟨_,_,_⟩) H hloc) (by
    simpa only [Rat.cast_intCast, Rat.cast_ofNat] using
      mem_scale (reductionExponent q:ℚ) (I := ⟨anchorLo 96,anchorHi 96,by decide +kernel⟩) H₂)

private def pick (I : IntervalRat) (upper : Bool) : ℚ := if upper then I.hi else I.lo

private def offset (j : ℕ) (up : Bool) : ℤ := anchorValues[j]?.getD 0 + (if up then 1 else 0)

private def rawSide (q : ℚ) (upper : Bool) : Option LogFraction :=
  let m := reduceMantissa q
  let k := reductionExponent q
  let j := ⌊64*m⌋₊-32
  let r := m/anchorX j
  let u := (r-1)/(r+1)
  if u.num.natAbs < u.den then
    let f := LogFraction.correction u.num u.den upper
    some (f.addAnchor (offset j upper+k*offset 96 (if 0≤k then upper else !upper)))
  else none

private theorem correction_ref {u r : ℚ} (he : u=(r-1)/(r+1)) (hu : u.num.natAbs < u.den) (up : Bool) :
    (LogFraction.correction u.num u.den up).value =
      if up then reducedCenter r 3+|logRadius r 3| else reducedCenter r 3-|logRadius r 3| := by
  have H := LogFraction.correction_eq u.num u.den hu
  simp only [Rat.num_div_den] at H
  have hd : (0:ℚ)<u.den := by exact_mod_cast u.den_pos
  have bound : |u| < 1 := by
    rw [← u.num_div_den,abs_div,abs_of_pos hd,div_lt_one hd,←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast hu
  have hh : 0 < 1-u^2 := by nlinarith [sq_abs u, mul_pos (sub_pos.mpr bound) (show 0<1+|u| by positivity)]
  have heq : logRadius r 3 = 2*|u|^7/(1-u^2) := by simp [logRadius,he]
  have hc : reducedCenter r 3 = 2*(u+u^3/3+u^5/5) := by
    rw [reducedCenter,←he]
    norm_num [oddTerms]
  rw [heq,abs_of_nonneg (div_nonneg (by positivity) hh.le),hc]
  cases up
  · exact congrArg Prod.fst H
  · exact congrArg Prod.snd H

private theorem rawSide_value {q : ℚ} {f : LogFraction} (up : Bool) (h : rawSide q up = some f) :
    f.value = pick (fastLog q 3) up := by
  let m := reduceMantissa q
  let k := reductionExponent q
  let j := ⌊64*m⌋₊-32
  let r := m/anchorX j
  let u := (r-1)/(r+1)
  change (if u.num.natAbs < u.den then some ((LogFraction.correction u.num u.den up).addAnchor (offset j up+k*offset 96 (if 0≤k then up else !up))) else none) = some f at h
  split at h
  next hu =>
    have heq := Option.some.inj h
    rw [←heq]
    have hden : (LogFraction.correction u.num u.den up).denominator ≠ 0 := by
      have hg := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hu (by decide : (2:ℕ)≠0))
      change 15*u.den^5*(u.den^2-u.num.natAbs^2)≠0
      positivity
    rw [LogFraction.addAnchor_value _ _ hden,correction_ref (r:=r) rfl hu]
    change _ = pick (((⟨anchorLo j,anchorHi j,_⟩ : IntervalRat).add
      ⟨reducedCenter r 3-|logRadius r 3|,reducedCenter r 3+|logRadius r 3|,_⟩).add
      (scale (k:ℚ) ⟨anchorLo 96,anchorHi 96,_⟩)) up
    by_cases hk : 0≤k
    · have hkq : (0:ℚ)≤k := by exact_mod_cast hk
      cases up <;> simp [pick,scale,offset,anchorLo,anchorHi,IntervalRat.add,hk,hkq] <;> ring
    · have hkq : ¬(0:ℚ)≤k := by exact_mod_cast hk
      cases up <;> simp [pick,scale,offset,anchorLo,anchorHi,IntervalRat.add,hk,hkq] <;> ring
  next hn => simp at h

/-- The original directed rounding of a scaled three-term log enclosure. -/
def referenceRound (s q : ℚ) (up : Bool) :=
  pick ((IntervalDyadic.ofIntervalRat (scale s (fastLog q 3)) (-80)).toIntervalRat) up

/-- Integer evaluation of a scaled log endpoint. Rational normalization is
deferred until after rounding to the certificate grid. -/
def roundedLogEndpoint (s q : ℚ) (up : Bool) :=
  match rawSide q (if 0≤s then up else !up) with
  | none => referenceRound s q up
  | some f => f.round s up

theorem roundedLogEndpoint_eq (s q : ℚ) (up : Bool) : roundedLogEndpoint s q up = referenceRound s q up := by
  unfold roundedLogEndpoint
  cases he : rawSide q (if 0≤s then up else !up) with
  | none => rfl
  | some f =>
    change f.round s up = _
    rw [LogFraction.round_eq,rawSide_value _ he]
    by_cases hs : 0≤s
    all_goals cases up <;>
      simp [referenceRound,pick,scale,hs,IntervalDyadic.ofIntervalRat,IntervalDyadic.toIntervalRat,
        Dyadic.toRat_scale2,Dyadic.toRat_ofInt] <;> ring


end Frankl.Numerics
