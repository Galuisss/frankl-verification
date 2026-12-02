import Frankl.EntropyIID

/-! Exponential upper tails for empirical bit frequencies, using finite sums. -/

noncomputable section
namespace Frankl.FiniteLaw

open Finset Filter
open scoped BigOperators Topology

variable {α : Type*} [Fintype α] [DecidableEq α]

def bitValue (b : Bool) : ℝ := if b then 1 else 0

theorem bitValue_mem (b : Bool) : bitValue b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> norm_num [bitValue]

theorem mean_bit_mem (p : FiniteLaw α) (bit : α → Bool) :
    p.mean (fun a => bitValue (bit a)) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact p.mean_nonneg (fun a => (bitValue_mem (bit a)).1)
  · simpa only [mean_const] using p.mean_mono (fun a => (bitValue_mem (bit a)).2)

theorem mean_exp_bit (p : FiniteLaw α) (bit : α → Bool) (t : ℝ) :
    p.mean (fun a => Real.exp (t*bitValue (bit a))) =
      1-p.mean (fun a => bitValue (bit a))+
        p.mean (fun a => bitValue (bit a))*Real.exp t := by
  have he (a) : Real.exp (t*bitValue (bit a)) =
      1+(Real.exp t-1)*bitValue (bit a) := by cases h : bit a <;> simp [h,bitValue]
  simp_rw [he,mean_add,mean_const,mean_smul]
  ring

theorem eventMass_le_mean_div_of (p : FiniteLaw α) (E : α → Prop) [DecidablePred E]
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) (r : ℝ) (hr : 0 < r)
    (hE : ∀ a, E a → r ≤ g a) : p.eventMass E ≤ p.mean g/r := by
  apply (le_div_iff₀ hr).mpr
  unfold eventMass mean
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  by_cases ha : E a
  · simpa only [ite_eq_left ha] using mul_le_mul_of_nonneg_left (hE a ha) (p.nonneg a)
  · simp only [ite_eq_right ha,zero_mul]
    exact mul_nonneg (p.nonneg a) (hg a)

theorem exists_bit_chernoff_base (p : FiniteLaw α) (bit : α → Bool) (a : ℝ)
    (ha : p.mean (fun x => bitValue (bit x)) < a) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k : ℕ,
      (p.iid k).eventMass (fun w => (k : ℝ)*a ≤ ∑ i, bitValue (bit (w i))) ≤ r^k := by
  classical
  let s := p.mean (fun x => bitValue (bit x))
  let M := fun t : ℝ => (1-s+s*Real.exp t)*Real.exp (-a*t)
  have hd : HasDerivAt M (s-a) 0 := by
    have h₁ := (hasDerivAt_const (0 : ℝ) (1-s)).add ((Real.hasDerivAt_exp 0).const_mul s)
    have h₂ := (((hasDerivAt_id (0 : ℝ)).const_mul (-a)).exp)
    convert h₁.mul h₂ using 1
    · funext t
      rfl
    · simp
      ring
  obtain ⟨t,ht,htM⟩ := exists_positive_argument_lt hd (by exact sub_neg.mpr ha)
  have hM₀ : M 0 = 1 := by simp [M]
  rw [hM₀] at htM
  have hs := p.mean_bit_mem bit
  have hMpos : 0 < M t := by
    have he : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    apply mul_pos _ (Real.exp_pos _)
    dsimp only [s] at *
    nlinarith [hs.1]
  refine ⟨M t,hMpos,htM,?_⟩
  intro k
  have h := (p.iid k).eventMass_le_mean_div_of
    (fun w => (k : ℝ)*a ≤ ∑ i, bitValue (bit (w i)))
    (fun w => Real.exp (t*∑ i, bitValue (bit (w i))))
    (fun _ => (Real.exp_pos _).le)
    (Real.exp (t*((k : ℝ)*a))) (Real.exp_pos _) (fun w hw =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw ht.le))
  rw [p.iid_mean_exp_sum k (fun x => bitValue (bit x)) t,p.mean_exp_bit bit t] at h
  have hpow : Real.exp (t*((k : ℝ)*a)) = (Real.exp (t*a))^k := by
    rw [show t*((k : ℝ)*a) = (k : ℝ)*(t*a) by ring,Real.exp_nat_mul]
  rw [hpow,← div_pow] at h
  have hr : (1-s+s*Real.exp t)/Real.exp (t*a) = M t := by
    simp only [M,div_eq_mul_inv,← Real.exp_neg]
    congr 1
    ring
  rw [hr] at h
  exact h

theorem polynomial_geometric_tendsto {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (m : ℕ) :
    Tendsto (fun k : ℕ => (k+1 : ℝ)^m*r^k) atTop (𝓝 0) := by
  let b := -Real.log r
  have hb : 0 < b := neg_pos.mpr (Real.log_neg hr₀ hr₁)
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith : ∀ k : ℕ, (k : ℝ) ≤ (k : ℝ)+1)
      tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) b hb).comp
    hnat
  have hc := h.const_mul (Real.exp b)
  convert hc using 1
  · funext k
    dsimp only [Function.comp_apply]
    rw [Real.rpow_natCast]
    have he : Real.exp b * Real.exp (-b*(k+1)) = r^k := by
      rw [← Real.exp_add]
      rw [show b + -b*((k : ℝ)+1) = (k : ℝ)*Real.log r by dsimp [b]; ring,
        Real.exp_nat_mul,Real.exp_log hr₀]
    calc
      _ = (k+1 : ℝ)^m*(Real.exp b*Real.exp (-b*(k+1))) := by rw [he]
      _ = _ := by ring
  · simp

end Frankl.FiniteLaw
