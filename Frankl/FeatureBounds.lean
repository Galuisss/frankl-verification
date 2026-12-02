import Frankl.KnotPotential
import Frankl.FeatureGrid

namespace Frankl
open Real Set Certificate Numerics
noncomputable section

def features (x : ℝ) : Fin 11 → ℝ :=
  ![1, x, binEntropy x, phi x, residualFeature x, earlyPotential x+8, latePotential x+8,
    improvement x, (improvement x)^2, tableAmplitude x, amplitude x]


/-- Continuous meaning of the packed feature bounds. At a jump the chosen
fine cell must be compatible with the actual response value. -/
def CoarseFeatureBounds : Prop :=
  ∀ (box : Fin 26161) (i : ℕ), i<153600 → coarseFirst box ≤ i → i < coarseEnd box →
    ∀ x ∈ Icc (0:ℝ) 1, Compatible i x → ∀ j : Fin 11,
      ((coarseLower box j:ℚ):ℝ) ≤ features x j ∧ features x j ≤ ((coarseUpper box j:ℚ):ℝ)

end
end Frankl
