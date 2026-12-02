import Frankl.CalibratedCells.B12_001

namespace Frankl.Numerics

theorem checkedB12 : Rect CalibratedAt ⟨(2/5),(1/2),.linear⟩ ⟨(1/2),(67/100),.circle⟩ :=
  (rect_join_right checkedB12_000
    checkedB12_001)

end Frankl.Numerics
