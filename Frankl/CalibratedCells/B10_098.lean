import Frankl.CalibratedCells.B10_097

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_098 : Rect CalibratedAt ⟨(2/5),(9/20),.linear⟩ ⟨(2053/10240),(2051/8192),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(2053/10240),(34891/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(34891/163840),(18467/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(2053/10240),(34891/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(34891/163840),(18467/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(18467/81920),(38977/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(38977/163840),(2051/8192),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(18467/81920),(38977/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(38977/163840),(2051/8192),.baseline⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(2053/10240),(18467/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(2053/10240),(18467/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(18467/81920),(2051/8192),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(18467/81920),(2051/8192),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
