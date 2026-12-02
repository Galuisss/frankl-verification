import Frankl.CalibratedCells.B21_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB21_001 : Rect CalibratedAt ⟨(117/200),(67/100),.circle⟩ ⟨(2/5),(1/2),.linear⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(2/5),(17/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(2/5),(17/40),.linear⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(2/5),(33/80),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(33/80),(17/40),.linear⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(17/40),(7/16),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(7/16),(9/20),.linear⟩) (by decide +kernel))))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(19/40),(1/2),.linear⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(9/20),(37/80),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(37/80),(19/40),.linear⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(19/40),(1/2),.linear⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(19/40),(39/80),.linear⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(39/80),(1/2),.linear⟩) (by decide +kernel)))))))

end Frankl.Numerics
