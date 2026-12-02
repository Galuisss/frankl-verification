import Frankl.CalibratedCells.B20_013

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_014 : Rect CalibratedAt ⟨(1/2),(217/400),.circle⟩ ⟨(2123/81920),(2083/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(2123/81920),(6289/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(2123/81920),(6289/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
