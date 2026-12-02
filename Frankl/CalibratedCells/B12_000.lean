import Frankl.CalibratedCells.B11_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB12_000 : Rect CalibratedAt ⟨(2/5),(1/2),.linear⟩ ⟨(1/2),(117/200),.circle⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2/5),(17/40),.linear⟩) (R := ⟨(1/2),(217/400),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(9/20),.linear⟩) (R := ⟨(1/2),(217/400),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(2/5),(17/40),.linear⟩) (R := ⟨(217/400),(117/200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(9/20),.linear⟩) (R := ⟨(217/400),(117/200),.circle⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(1/2),(217/400),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(1/2),(217/400),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(217/400),(117/200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(217/400),(117/200),.circle⟩) (by decide +kernel)))))

end Frankl.Numerics
