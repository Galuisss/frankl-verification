import Frankl.Endpoint
import Frankl.LocalGains
import Mathlib.Algebra.QuadraticDiscriminant

namespace Frankl
open Real FiniteLaw Set

theorem deficit_symm (x y : ℝ) : deficit x y = deficit y x := by unfold deficit; rw [mul_comm y x]; ring
theorem deficit_diag_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ deficit x x := by
  rw [← (hasSum_deficit hx hx).tsum_eq]
  exact tsum_nonneg fun n => by rw [mul_assoc, ← sq]; exact mul_nonneg (kernelWeight_pos n).le (sq_nonneg _)

theorem deficit_cauchy {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    deficit x y ≤ sqrt (deficit x x)*sqrt (deficit y y) := by
  have H (t : ℝ) : 0 ≤ deficit x x*(t*t)+(2*deficit x y)*t+deficit y y := by
    let X : Bool → ℝ := fun b => if b then x else y
    let c : Bool → ℝ := fun b => if b then t else 1
    have hh := deficit_positiveSemidefinite X c (fun b => by cases b <;> first | exact hx | exact hy)
    simp [X,c,deficit_symm y x] at hh
    linarith only [hh]
  have hd := discrim_le_zero H
  unfold discrim at hd
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt (deficit_diag_nonneg hx),sq_sqrt (deficit_diag_nonneg hy)]
  nlinarith

theorem deficit_mean_diagonal {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    (X : Ω → ℝ) (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    (pairMean p fun i j => deficit (X i) (X j)) ≤ (p.mean (fun i => sqrt (deficit (X i) (X i))))^2 := by
  simpa only [pairMean_product, sq] using pairMean_mono p (fun i j => deficit_cauchy (hx i) (hx j))

noncomputable def clippedFeature (x : ℝ) := min (sqrt (x*binEntropy x)) ((3/2)*binEntropy x)

/-- The scalar clipped-tail inequality suffices for the expected loss at any cut. -/
theorem tail_from_scalar {Ω Υ : Type*} [Fintype Ω] [Fintype Υ]
    (p : FiniteLaw Ω) (X : Ω → ℝ) (Y : Ω → Υ) (hx : ∀ i, X i ∈ Icc (0:ℝ) 1)
    (hs : 1-p.mean X ≤ 0.385) (he : p.mean (fun i => binEntropy (X i)) ≤ 0.2)
    (hscalar : ∀ i, sqrt ((13/2)*deficit (X i) (X i)) ≤
      clippedFeature (X i)/(2*sqrt (167/200)) + sqrt ((3/4)*(37/10)*gainWeight*binEntropy (diagonalInput (X i)))) :
    (13/2)*(pairMean p fun i j => deficit (X i) (X j)) ≤
      p.mean (fun i => (p.conditionOr Y (Y i)).mean X * binEntropy (X i)) +
      (37/10)*baselineQ*(p.mean (fun i => phi (X i)))^2 := by
  let cost := p.mean (fun i => (p.conditionOr Y (Y i)).mean X * binEntropy (X i))
  let b := p.mean (fun i => clippedFeature (X i))
  let d := p.mean (fun i => sqrt (deficit (X i) (X i)))
  let t := p.mean (fun i => phi (X i))
  have hcost : 0 ≤ cost := p.mean_nonneg (fun i => mul_nonneg
    ((p.conditionOr Y (Y i)).mean_nonneg (fun a => (hx a).1)) (binEntropy_nonneg (hx i).1 (hx i).2))
  have hb := p.clipped_moment (K := 3/2) (by norm_num) Y X (fun i => binEntropy (X i)) hx
    (fun i => binEntropy_nonneg (hx i).1 (hx i).2)
  change b^2 ≤ _*cost at hb
  have Hb : b^2 ≤ (167/200)*cost := hb.trans (mul_le_mul_of_nonneg_right (by linarith) hcost)
  have hd : 0 ≤ d := p.mean_nonneg fun _ => sqrt_nonneg _
  have ht : 0 ≤ t := p.mean_nonneg fun _ => sqrt_nonneg _
  have hq : 0 ≤ gainWeight := by linarith [gainWeight_pos]
  have hQ : baselineQ = gainWeight*log 2 := rfl
  have hQ0 : 0 ≤ baselineQ := by rw [hQ]; positivity
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  have phi_sq (i) : (phi (X i))^2*log 2 = binEntropy (diagonalInput (X i)) := by
    apply (eq_div_iff hlog.ne').mp
    exact sq_sqrt (div_nonneg (binEntropy_nonneg (diagonalInput_unit (hx i)).1
      (diagonalInput_unit (hx i)).2) hlog.le)
  have rhs (i) : sqrt ((3/4)*(37/10)*gainWeight*binEntropy (diagonalInput (X i))) =
      (sqrt 3/2)*sqrt ((37/10)*baselineQ)*phi (X i) := by
    rw [←phi_sq,hQ]
    have hphi : 0 ≤ phi (X i) := sqrt_nonneg _
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),mul_pow,mul_pow,div_pow,sq_sqrt (by norm_num),sq_sqrt (by positivity)]
    ring
  have H := p.mean_mono hscalar
  simp_rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 13/2),rhs,
    show ∀ z : ℝ, z/(2*sqrt (167/200)) = (2*sqrt (167/200))⁻¹*z by intro; ring] at H
  simp only [mean_add,mean_smul] at H
  change sqrt (13/2)*d ≤ (2*sqrt (167/200))⁻¹*b + sqrt 3/2*sqrt (37/10*baselineQ)*t at H
  let A := b/sqrt (167/200)
  let B := sqrt (37/10*baselineQ)*t
  have hA : A^2 ≤ cost := by
    dsimp [A]
    rw [div_pow,sq_sqrt (by norm_num),div_le_iff₀ (by norm_num)]
    linarith
  have hB : B^2 = 37/10*baselineQ*t^2 := by dsimp [B]; rw [mul_pow,sq_sqrt (by positivity)]
  have HH : sqrt (13/2)*d ≤ (1/2)*A+(sqrt 3/2)*B := by
    convert H using 1; dsimp [A,B]; ring
  have cs : ((1/2:ℝ)*A+(sqrt 3/2)*B)^2 ≤ A^2+B^2 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sq_nonneg (sqrt 3*A-B),
      congrArg (fun z : ℝ => z*(A^2+B^2)) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  have hh := (pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hd) HH 2).trans cs
  rw [mul_pow,sq_sqrt (by norm_num),hB] at hh
  have hD := deficit_mean_diagonal p X hx
  change _ ≤ d^2 at hD
  change _ ≤ cost+37/10*baselineQ*t^2
  linarith

end Frankl
