import Frankl.CalibratedCells.B22_006

namespace Frankl.Numerics

theorem checkedB22 : Rect CalibratedAt ⟨(1/2),(67/100),.circle⟩ ⟨(1/2),(67/100),.circle⟩ :=
  (rect_join_right (rect_join_left checkedB22_000
    checkedB22_001)
    (rect_join_left checkedB22_002
    (rect_join_right checkedB22_003
    (rect_join_left checkedB22_004
    (rect_join_right checkedB22_005
    checkedB22_006)))))

end Frankl.Numerics
