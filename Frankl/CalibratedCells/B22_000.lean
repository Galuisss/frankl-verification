import Frankl.CalibratedCells.B21_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB22_000 : Rect CalibratedAt ⟨(1/2),(117/200),.circle⟩ ⟨(1/2),(117/200),.circle⟩ :=
  (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(1/2),(217/400),.circle⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(1/2),(417/800),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(417/800),(217/400),.circle⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(217/400),(451/800),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(451/800),(117/200),.circle⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(217/400),(451/800),.circle⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(451/800),(117/200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(451/800),(117/200),.circle⟩) (by decide +kernel))))))

end Frankl.Numerics
