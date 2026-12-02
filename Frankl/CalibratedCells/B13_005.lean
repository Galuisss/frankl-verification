import Frankl.CalibratedCells.B13_004

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB13_005 : Rect CalibratedAt ⟨(9/20),(1/2),.linear⟩ ⟨(569/800),(301/400),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(19/40),(39/80),.linear⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(19/40),(39/80),.linear⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
