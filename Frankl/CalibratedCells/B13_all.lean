import Frankl.CalibratedCells.B13_007

namespace Frankl.Numerics

theorem checkedB13 : Rect CalibratedAt ⟨(2/5),(1/2),.linear⟩ ⟨(67/100),1,.baseline⟩ :=
  (rect_join_right (rect_join_right (rect_join_left (rect_join_right (rect_join_left checkedB13_000
    checkedB13_001)
    checkedB13_002)
    (rect_join_right (rect_join_left checkedB13_003
    checkedB13_004)
    checkedB13_005))
    checkedB13_006)
    checkedB13_007)

end Frankl.Numerics
