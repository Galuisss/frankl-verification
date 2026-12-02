import Frankl.CalibratedCells.B10_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB11_000 : Rect CalibratedAt ⟨(2/5),(1/2),.linear⟩ ⟨(2/5),(1/2),.linear⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2/5),(17/40),.linear⟩) (R := ⟨(2/5),(17/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(9/20),.linear⟩) (R := ⟨(2/5),(17/40),.linear⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(2/5),(17/40),.linear⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(9/20),.linear⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel))))
    (rect_join_right (calibrated_cell (S := ⟨(9/20),(1/2),.linear⟩) (R := ⟨(2/5),(17/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(1/2),.linear⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(9/20),.linear⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(9/20),.linear⟩) (R := ⟨(19/40),(1/2),.linear⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(9/20),(1/2),.linear⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(1/2),.linear⟩) (R := ⟨(19/40),(1/2),.linear⟩) (by decide +kernel)))))

end Frankl.Numerics
