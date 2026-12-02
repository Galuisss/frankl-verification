import Frankl.CalibratedCells.B22_001

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB22_002 : Rect CalibratedAt ⟨(1/2),(117/200),.circle⟩ ⟨(117/200),(67/100),.circle⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(117/200),(97/160),.circle⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(97/160),(251/400),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(97/160),(251/400),.circle⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(117/200),(97/160),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(117/200),(97/160),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(97/160),(251/400),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(97/160),(251/400),.circle⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(251/400),(519/800),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(251/400),(519/800),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(519/800),(67/100),.circle⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(251/400),(519/800),.circle⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(251/400),(1021/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(1021/1600),(519/800),.circle⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(519/800),(211/320),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(211/320),(67/100),.circle⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(519/800),(211/320),.circle⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(451/800),(919/1600),.circle⟩) (R := ⟨(211/320),(67/100),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(919/1600),(117/200),.circle⟩) (R := ⟨(211/320),(67/100),.circle⟩) (by decide +kernel))))))))

end Frankl.Numerics
