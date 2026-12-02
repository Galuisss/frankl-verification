import Frankl.CalibratedCells.B23_003

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_004 : Rect CalibratedAt ⟨(1/2),(117/200),.circle⟩ ⟨(301/400),(167/200),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(301/400),(127/160),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(301/400),(127/160),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(127/160),(167/200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(301/400),(127/160),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(127/160),(167/200),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
