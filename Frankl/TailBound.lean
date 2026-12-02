import Frankl.TailCells.TAll
import Frankl.RankLaw

namespace Frankl
open Real Set FiniteLaw Numerics
noncomputable section

theorem clipped_scalar {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ScalarTail x := by
  by_cases h : x ≤ 1/65536 ∨ 1-1/65536 ≤ x
  · exact end_scalarTail hx h
  · apply TCover x
    unfold Certificate.Encloses
    norm_num
    constructor <;> push_neg at h <;> linarith [h.1,h.2]

theorem deficit_cost_nonneg {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℝ)
    (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) : 0 ≤ pairMean p (fun i j => deficit (X i) (X j)) := by
  rw [←(deficit_energy p X hx).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (kernelWeight_pos n).le (sq_nonneg _)

theorem residual_mean_nonneg {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (X : Ω → ℝ)
    (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    0 ≤ baselineQ*(p.mean (phi ∘ X))^2-pairMean p (fun i j => deficit (X i) (X j)) := by
  have h := residual_lower p X (phi ∘ X) baselineQ hx (fun i => (phi_unit (hx i)).1)
    (fun i => phi_zero_only (hx i))
  exact (mul_nonneg (p.mean_nonneg fun i => (phi_unit (hx i)).1)
    (p.mean_nonneg fun i => (residualFeature_bounds (hx i)).1)).trans h

/-- Every tail coordinate earns at least 0.00063 times its entropy, uniformly
over the early observation and allowing unequal column means. -/
theorem low_entropy_margin {Ω Υ : Type*} [Fintype Ω] [Fintype Υ]
    (p : FiniteLaw Ω) (X : Ω → ℝ) (Y : Ω → Υ) (g : ℝ)
    (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) (he : p.mean (binEntropy ∘ X) ≤ 17/100)
    (hs : baselineMean-1636/10^6-1/10^9 ≤ p.mean X)
    (hg : baselineQ*(p.mean (phi ∘ X))^2 -
      pairMean p (fun i j => deficit (X i) (X j)) ≤ g) :
    let e := p.mean (binEntropy ∘ X)
    let s := p.mean X
    let U := pairMean p (fun i j => binEntropy (X i*X j))
    63/100000*e ≤ 273024/10^5*(U-e)+3917801/10^6*g -
      2*(3917801/10^6)*(baselineMean-s)*e +
      p.mean (fun i => ((p.conditionOr Y (Y i)).mean X-baselineMean)*binEntropy (X i)) := by
  dsimp only
  let s := p.mean X
  let e := p.mean (binEntropy ∘ X)
  let U := pairMean p (fun i j => binEntropy (X i*X j))
  let L := pairMean p (fun i j => deficit (X i) (X j))
  let T := baselineQ*(p.mean (phi ∘ X))^2
  let H := p.mean (fun i => (p.conditionOr Y (Y i)).mean X * binEntropy (X i))
  have hp := baseline_constant_bounds.1
  have het : p.mean (fun i => binEntropy (X i)) ≤ 0.2 := by
    change p.mean (fun i => binEntropy (X i)) ≤ _ at he
    linarith
  have h₁ := tail_from_scalar p X Y hx (by linarith) het
    (fun i => clipped_scalar (hx i))
  change 13/2*L ≤ H+37/10*baselineQ*(p.mean (phi ∘ X))^2 at h₁
  have hL : 0 ≤ L := deficit_cost_nonneg p X hx
  have hP : 0 ≤ T-L := residual_mean_nonneg p X hx
  change T-L ≤ g at hg
  have hcost := deficit_as_cost p X
  change L = 2*s*e-U at hcost
  have hE : 0 ≤ e := p.mean_nonneg (fun i => binEntropy_nonneg (hx i).1 (hx i).2)
  have hcoef : 63/100000 ≤ 273024/10^5*(2*s-1)-baselineMean-2*(3917801/10^6)*(baselineMean-s) := by
    dsimp [s]; linarith [certified_tail_margin]
  have hh : p.mean (fun i => ((p.conditionOr Y (Y i)).mean X-baselineMean)*binEntropy (X i)) =
      H-baselineMean*e := by
    simp only [sub_mul,mean_sub,mean_smul,H,e,Function.comp_def]
  rw [hh]
  change 63/100000*e ≤ 273024/10^5*(U-e)+3917801/10^6*g-
    2*(3917801/10^6)*(baselineMean-s)*e+(H-baselineMean*e)
  have hH : 13/2*L ≤ H+37/10*T := by simpa only [T,mul_assoc] using h₁
  nlinarith only [hcost, hH,hL,hP,hg,mul_le_mul_of_nonneg_right hcoef hE]

end
end Frankl
