import Mathlib.Data.Fin.VecNotation
import Frankl.Moments

namespace Frankl
open FiniteLaw Finset

/-- A supporting plane for a single rank and a single posterior-moment cell. -/
structure Plane where
  M : ℝ
  k : ℝ
  l : ℝ
  n : ℝ
  ρ : ℝ
  η : ℝ
  u : ℝ
  v : ℝ

namespace Plane
noncomputable def coeff (P : Plane) (m s Q z lam mu w a b : ℝ) : Fin 11 → ℝ :=
  let C := mu - P.ρ - P.η
  let H := (1-w)/2 + P.η
  ![-8 - P.M*s + (lam+P.ρ)*Q*a*b + P.k*z + P.l*a - P.n*b - Q*P.ρ*P.u^2 - H*P.v^2,
    P.M, lam*(2*s-1)-2*mu*(m-s)-P.k, -(lam+P.ρ)*Q*(a+b)-P.l+P.n,
    (lam+mu-P.η)*a, w, 1-w, 2*C*Q*a, -C*Q, 2*Q*P.ρ*P.u, 2*H*P.v]

def Feasible (P : Plane) (mu : ℝ) : Prop :=
  0 ≤ P.k ∧ 0 ≤ P.l ∧ 0 ≤ P.n ∧ 0 ≤ P.ρ ∧ 0 ≤ P.η ∧ P.ρ+P.η ≤ mu

/-- Lower bound on J in terms of the eleven feature means, before rounding. -/
theorem lower (P : Plane) {m s Q z lam mu w a b e t d E N A A₂ T B P₀ U G : ℝ}
    (hP : P.Feasible mu) (hQ : 0 ≤ Q) (hw : w ≤ 1) (hlam : 0 ≤ lam)
    (he : z ≤ e) (ha : a ≤ t) (hb : t ≤ b) (hA : 0 ≤ A)
    (hP₀ : a*d ≤ P₀) (hU : U = 2*s*e-Q*t^2+P₀)
    (hGc : P₀+Q*(2*t*A-A₂) ≤ G) (hGt : P₀+Q*(T^2-t^2) ≤ G) (hGa : B^2 ≤ G) :
    ∑ i : Fin 11, P.coeff m s Q z lam mu w a b i * ![1,s,e,t,d,E+8,N+8,A,A₂,T,B] i ≤
      lam*(U-e)+mu*G-2*mu*(m-s)*e + w*E+(1-w)*N+(1-w)/2*B^2 := by
  obtain ⟨hk,hl,hn,hρ,hη,halloc⟩ := hP
  let C := mu-P.ρ-P.η
  let H := (1-w)/2+P.η
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have h₁ := mul_le_mul_of_nonneg_left hGc hC
  have h₂ := mul_le_mul_of_nonneg_left hGt hρ
  have h₃ := mul_le_mul_of_nonneg_left hGa hη
  have hres := mul_le_mul_of_nonneg_left hP₀ (by linarith : 0 ≤ lam+mu-P.η)
  have hcell := mul_nonneg (mul_nonneg (add_nonneg hlam hρ) hQ)
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
  have hband := mul_nonneg (mul_nonneg hC hQ) (mul_nonneg (sub_nonneg.mpr ha) hA)
  have htable := mul_nonneg (mul_nonneg hρ hQ) (sq_nonneg (T-P.u))
  have harc := mul_nonneg hH (sq_nonneg (B-P.v))
  have hent := mul_nonneg hk (sub_nonneg.mpr he)
  have hlo := mul_nonneg hl (sub_nonneg.mpr ha)
  have hhi := mul_nonneg hn (sub_nonneg.mpr hb)
  rw [hU]
  simp [coeff, Fin.sum_univ_succ]
  dsimp [H,C] at h₁ hband harc
  linarith only [h₁,h₂,h₃,hres,hcell,hband,htable,harc,hent,hlo,hhi]

/-- A pointwise feature inequality on the unit interval also bounds the
expectation for every finitely supported posterior law. -/
theorem lower_of_boxes {α : Type*} [Fintype α] (p : FiniteLaw α)
    (z : α → Fin 11 → ℝ) (c : Fin 11 → ℝ) (L : ℝ)
    (hl : ∀ x, L ≤ ∑ i, c i*z x i) :
    L ≤ ∑ i, c i*p.mean (fun x => z x i) := by
  have h := p.mean_mono hl
  rw [p.mean_const] at h
  apply le_trans h (le_of_eq ?_)
  simp only [mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  ring

end Plane
end Frankl
