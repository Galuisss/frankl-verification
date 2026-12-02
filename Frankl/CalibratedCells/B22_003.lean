import Frankl.CalibratedCells.B22_002

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB22_003 : Rect CalibratedAt ⟨(117/200),(67/100),.circle⟩ ⟨(117/200),(251/400),.circle⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(117/200),(97/160),.circle⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(117/200),(953/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(953/1600),(97/160),.circle⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(97/160),(987/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(987/1600),(251/400),.circle⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(97/160),(987/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(987/1600),(251/400),.circle⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(117/200),(953/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(953/1600),(97/160),.circle⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(117/200),(953/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(953/1600),(97/160),.circle⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(97/160),(987/1600),.circle⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(987/1600),(251/400),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(987/1600),(251/400),.circle⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(97/160),(987/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(97/160),(987/1600),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(987/1600),(251/400),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(987/1600),(251/400),.circle⟩) (by decide +kernel)))))))

end Frankl.Numerics
