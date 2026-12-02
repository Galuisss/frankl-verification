import Frankl.CalibratedCells.B23_006

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_007 : Rect CalibratedAt ⟨(117/200),(251/400),.circle⟩ ⟨(569/800),(301/400),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(117/200),(953/1600),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(953/1600),(97/160),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(97/160),(987/1600),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(987/1600),(251/400),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
