import Frankl.BaseKernel
import Frankl.BaselineDiagonal
import Frankl.ProtocolGains
import Frankl.BudgetFrequency
import Frankl.BudgetAssembly
import Frankl.RegularClosure

namespace Frankl
open Finset Set Real FiniteLaw
noncomputable section

theorem baseline_pointwise {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    deficit x y ≤ gainWeight * binEntropy (jointInput baseResponse x y) := by
  have hq := gainWeight_pos.trans' (by norm_num : (0:ℝ) ≤ 23/100)
  have hQ : 0 ≤ baselineQ := baseline_constant_bounds.2.2.1.trans' (by norm_num)
  have heq : baselineQ = gainWeight * log 2 := rfl
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : sqrt (deficit t t) ≤ sqrt baselineQ * phi t := by
    apply (sqrt_le_left (mul_nonneg (sqrt_nonneg _) (phi_unit ht).1)).2
    rw [mul_pow,sq_sqrt hQ,heq]
    have H := baseline_diagonal ht
    rw [← phi_sq_eq ht] at H
    linarith only [H]
  have H := (deficit_cauchy hx hy).trans (mul_le_mul (hd _ hx) (hd _ hy)
    (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) (phi_unit hx).1))
  have he : sqrt baselineQ*phi x*(sqrt baselineQ*phi y) = gainWeight*(log 2*phi x*phi y) := by
    calc _ = (sqrt baselineQ)^2*(phi x*phi y) := by ring
         _ = _ := by rw [sq_sqrt hQ,heq]; ring
  rw [he] at H
  exact H.trans (mul_le_mul_of_nonneg_left (baseline_product hx hy) hq)

theorem baseline_local_gain {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℕ → Bool)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, AdmissibleResponse (f i)) (i : ℕ) (hfi : f i = baseResponse) :
    0 ≤ p.independentLocalEntropy X i + gainWeight*p.sharedLocalEntropy X f hf i -
      2*p.bitMean X i*p.localEntropy X i := by
  have h (x) (hx : x ∈ Icc (0:ℝ) 1) (y) (hy : y ∈ Icc (0:ℝ) 1) :
      (0:ℝ)*0 ≤ gainWeight*binEntropy (x*y+f i x*f i y)-deficit x y := by
    simpa only [zero_mul,sub_nonneg,hfi,jointInput] using (sub_nonneg.mpr (baseline_pointwise hx hy))
  simpa only [mean_const,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using
    p.protocol_transfer X f hf i (fun _ => 0) gainWeight h

/-- The baseline inequality already applies unconditionally to every finite
union-closed family with a nonempty member. -/
theorem baseline_family {n : ℕ} (F : Family (Fin n)) (hF : UnionClosed F) (hn : HasNonempty F) :
    cStar ≤ maxFrequency F := by
  obtain ⟨a,ha⟩ := hasNonempty_iff.mp hn
  have hf0 := count_pos_iff.mpr ha
  have hFpos := hn.nonempty.card_pos
  have hm0 := baseline_constant_bounds.1
  by_cases hcard : 1 < F.card
  · let coord : ℕ → Fin n := fun j => if hj : j<n then ⟨j,hj⟩ else a
    have hcov (b : Fin n) (_ : b ∈ support F) : ∃ j : Fin n,coord j=b :=
      ⟨b,by simp [coord,b.isLt]⟩
    letI : Nonempty {A // A∈F} := ⟨⟨hn.nonempty.choose,hn.nonempty.choose_spec⟩⟩
    let p := uniform {A // A∈F}
    let X := fun (A : {A // A∈F}) => rowBits coord A.1
    let f := fun _ : ℕ => baseResponse
    let hf := fun _ : ℕ => base_admissible
    let s := 1-maxFrequency F
    have Hgain := fun i => baseline_local_gain p X f hf i rfl
    have hEnt : ∑ i ∈ range n, p.localEntropy X i = log F.card :=
      uniform_family_entropy_chain F hn.nonempty coord n hcov
    have hU : ∑ i ∈ range n, p.independentLocalEntropy X i ≤ log F.card :=
      independent_union_entropy_budget hF p coord n
    have hV := shared_sign_union_entropy_budget hF p coord f hf n
    change (∑ i ∈ range n,p.sharedLocalEntropy X f hf i) ≤ log F.card at hV
    have H (i : ℕ) : 2*s*p.localEntropy X i ≤ p.independentLocalEntropy X i +
        gainWeight*p.sharedLocalEntropy X f hf i := by
      have hm : s ≤ p.bitMean X i := by
        by_cases hm : coord i ∈ support F
        · exact uniform_absence_mean_lower F hn.nonempty coord i hm
        · have he := uniform_absence_probability F hn.nonempty (coord i)
          change p.bitMean X i = 1-frequency F (coord i) at he
          simp [frequency,count_eq_zero_of_not_mem hm] at he
          dsimp [s]; linarith [maxFrequency_nonneg F]
      have he := p.conditionalEntropyOf_nonneg (fun a => X a i) (bitPrefix X i)
      change 0 ≤ p.localEntropy X i at he
      nlinarith [Hgain i,mul_le_mul_of_nonneg_right hm he]
    have h := sum_le_sum (s := range n) fun i _ => H i
    simp only [← mul_sum,sum_add_distrib,hEnt] at h
    have hq := gainWeight_pos.trans' (by norm_num : (0:ℝ) ≤ 23/100)
    have hlog := log_pos (show (1:ℝ) < F.card by exact_mod_cast hcard)
    have hh : 2*s ≤ 1+gainWeight := by
      apply (mul_le_mul_iff_left₀ hlog).mp
      linarith [mul_le_mul_of_nonneg_left hV hq]
    dsimp [s,gainWeight,baselineMean] at hh
    linarith
  · have he : F.card=1 := by omega
    have hc := count_le_card F a
    have hm := count_le_maxCount ha
    have h : maxFrequency F = 1 := by
      unfold maxFrequency
      have hmc := maxCount_le_card F
      have he' : maxCount F = 1 := by omega
      simp [he,he']
    rw [h]
    unfold baselineMean at hm0
    linarith

theorem cStar_le_cUC : cStar ≤ cUC := le_cUC_of_forall fun _ F hu hn => baseline_family F hu hn

end
end Frankl
