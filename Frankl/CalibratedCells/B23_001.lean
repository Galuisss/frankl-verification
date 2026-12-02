import Frankl.CalibratedCells.B23_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_001 : Rect CalibratedAt ⟨(1/2),(217/400),.circle⟩ ⟨(569/800),(301/400),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(1/2),(817/1600),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(817/1600),(417/800),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(417/800),(851/1600),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(851/1600),(217/400),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
