import Frankl.CalibratedCells.B21_001

namespace Frankl.Numerics

theorem checkedB21 : Rect CalibratedAt ⟨(1/2),(67/100),.circle⟩ ⟨(2/5),(1/2),.linear⟩ :=
  (rect_join_left checkedB21_000
    checkedB21_001)

end Frankl.Numerics
