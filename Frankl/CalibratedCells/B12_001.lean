import Frankl.CalibratedCells.B12_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB12_001 : Rect CalibratedAt ⟨(2/5),(1/2),.linear⟩ ⟨(117/200),(67/100),.circle⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2/5),(17/40),.linear⟩) (R := ⟨(117/200),(251/400),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(9/20),.linear⟩) (R := ⟨(117/200),(251/400),.circle⟩) (by decide +kernel)))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(17/40),.linear⟩) (R := ⟨(251/400),(519/800),.circle⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel))))
    (rect_join_right (calibrated_cell (S := ⟨(17/40),(9/20),.linear⟩) (R := ⟨(251/400),(519/800),.circle⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel))))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(117/200),(251/400),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(117/200),(251/400),.circle⟩) (by decide +kernel)))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(251/400),(519/800),.circle⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel))))
    (rect_join_right (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(251/400),(519/800),.circle⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(19/40),(39/80),.linear⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel)))))))

end Frankl.Numerics
