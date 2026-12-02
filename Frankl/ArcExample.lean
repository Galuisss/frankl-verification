import Frankl.ArcSquare
import Frankl.FeatureBoxes

namespace Frankl
open Real Set FiniteLaw Numerics
noncomputable section

/-- Exact gain on a two-point posterior with trivial shared history. -/
theorem two_point_arc_gain {p c : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hc : c ∈ arcBand) :
    let law := twoNodeLaw hp
    let x := fun b : Bool => if b then c else 0
    let U := pairMean law (fun i j => binEntropy (x i*x j))
    let V := pairMean law (fun i j => binEntropy (jointInput arcResponse (x i) (x j)))
    U+gainWeight*V-2*law.mean x*law.mean (binEntropy ∘ x) = p^2*(baselineQ-deficit c c) := by
  have hz : arcResponse 0=0 := by norm_num [arcResponse,arcBand,calibratedResponse,baseResponse]
  have hcc : jointInput arcResponse c c=1/2 := by
    unfold jointInput; simp only [arcResponse,ite_eq_left hc]
    exact circle_diag (by linarith [hc.1]) hc.2
  have h1 : binEntropy (jointInput arcResponse c c) = log 2 := by
    rw [hcc,show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.binEntropy_two_inv]
  have hz₁ (t : ℝ) : jointInput arcResponse 0 t=0 := by simp [jointInput,hz]
  have hz₂ (t : ℝ) : jointInput arcResponse t 0=0 := by simp [jointInput,hz]
  dsimp only
  simp [pairMean,FiniteLaw.mean,twoNodeLaw,Function.comp_apply,hz₁,hz₂,h1,
    gainWeight,baselineQ,deficit]
  ring

theorem arc_gap_at_062 : 509/100000 < baselineQ-deficit (62/100) (62/100) := by
  have H := arcGapBox_sound (a:=62/100) (b:=62/100) (x:=62/100)
    (by norm_num) (by norm_num) (by constructor <;> norm_num)
  have hc : (Box.minus (arcGapBox (62/100) (62/100)) (Box.point (50901/10^7))).zeroOrGreater = true := by
    decide +kernel
  have hh := Box.of_nonneg_check (H.minus (Box.holds_point (50901/10^7))) hc
  push_cast at hh
  linarith

end
end Frankl
