import Frankl.CalibratedCells.B20_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB21_000 : Rect CalibratedAt ⟨(1/2),(117/200),.circle⟩ ⟨(2/5),(1/2),.linear⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(2/5),(17/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(2/5),(17/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(19/40),(1/2),.linear⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(19/40),(1/2),.linear⟩) (by decide +kernel)))))

end Frankl.Numerics
