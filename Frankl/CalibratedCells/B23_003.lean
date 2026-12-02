import Frankl.CalibratedCells.B23_002

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_003 : Rect CalibratedAt ⟨(217/400),(117/200),.circle⟩ ⟨(569/800),(301/400),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(217/400),(177/320),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(177/320),(451/800),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(451/800),(919/1600),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(919/1600),(117/200),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
