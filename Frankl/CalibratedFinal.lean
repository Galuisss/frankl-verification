import Frankl.PieceCover
import Frankl.CalibratedCells.B23_all

namespace Frankl

theorem calibrated_product {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Real.log 2*(phi x*phi y+phi x*improvement y+improvement x*phi y) ≤
    Real.binEntropy (jointInput calibratedResponse x y) :=
  Numerics.calibrated_of_rectangles Numerics.checkedB10 Numerics.checkedB11 Numerics.checkedB12
    Numerics.checkedB13 Numerics.checkedB20 Numerics.checkedB21 Numerics.checkedB22 Numerics.checkedB23 hx hy

end Frankl
