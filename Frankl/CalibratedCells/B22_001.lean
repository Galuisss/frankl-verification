import Frankl.CalibratedCells.B22_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB22_001 : Rect CalibratedAt ⟨(117/200),(67/100),.circle⟩ ⟨(1/2),(117/200),.circle⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(1/2),(417/800),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(417/800),(217/400),.circle⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(1/2),(417/800),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(1/2),(417/800),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(417/800),(217/400),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(417/800),(217/400),.circle⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(217/400),(451/800),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(217/400),(451/800),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(451/800),(117/200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(451/800),(117/200),.circle⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(217/400),(451/800),.circle⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(217/400),(177/320),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(177/320),(451/800),.circle⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(451/800),(919/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(919/1600),(117/200),.circle⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(451/800),(919/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(919/1600),(117/200),.circle⟩) (by decide +kernel)))))))

end Frankl.Numerics
