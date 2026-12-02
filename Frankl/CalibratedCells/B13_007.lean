import Frankl.CalibratedCells.B13_006

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB13_007 : Rect CalibratedAt ⟨(2/5),(1/2),.linear⟩ ⟨(167/200),1,.baseline⟩ :=
  (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2/5),(9/20),.linear⟩) (R := ⟨(167/200),(367/400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(1/2),.linear⟩) (R := ⟨(167/200),(367/400),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(2/5),(1/2),.linear⟩) (R := ⟨(367/400),1,.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
