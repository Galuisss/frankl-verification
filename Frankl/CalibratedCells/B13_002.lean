import Frankl.CalibratedCells.B13_001

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB13_002 : Rect CalibratedAt ⟨(2/5),(9/20),.linear⟩ ⟨(569/800),(301/400),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
