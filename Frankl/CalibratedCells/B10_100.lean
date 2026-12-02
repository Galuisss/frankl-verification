import Frankl.CalibratedCells.B10_099

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_100 : Rect CalibratedAt ⟨(9/20),(1/2),.linear⟩ ⟨(2053/10240),(6149/20480),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(2053/10240),(18467/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(18467/81920),(2051/8192),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(2053/10240),(18467/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(18467/81920),(2051/8192),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(2051/8192),(22553/81920),.baseline⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(22553/81920),(6149/20480),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(22553/81920),(6149/20480),.baseline⟩) (by decide +kernel))))
    (rect_join_right (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(2051/8192),(22553/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(22553/81920),(6149/20480),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
