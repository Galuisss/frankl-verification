import Frankl.ArcCover
import Frankl.CalibratedFinal
import Frankl.MixedCells.A13_all

namespace Frankl
theorem arc_minorant {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    amplitude x*amplitude y ≤ gainWeight*Real.binEntropy (jointInput arcResponse x y)-deficit x y :=
  Numerics.arc_of_rectangles (fun _ hx _ hy => calibrated_product hx hy)
    Numerics.checkedA00 Numerics.checkedA01 Numerics.checkedA02 Numerics.checkedA03
    Numerics.checkedA10 Numerics.checkedA11 Numerics.checkedA12 Numerics.checkedA13 hx hy

end Frankl
