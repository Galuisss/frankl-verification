import Frankl.CalibratedCells.B22_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_000 : Rect CalibratedAt ⟨(1/2),(217/400),.circle⟩ ⟨(67/100),(569/800),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(1/2),(1617/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1617/3200),(817/1600),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(1/2),(817/1600),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(817/1600),(1651/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1651/3200),(417/800),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(817/1600),(417/800),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(1/2),(817/1600),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(817/1600),(417/800),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(417/800),(337/640),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(337/640),(851/1600),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(417/800),(851/1600),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(851/1600),(1719/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1719/3200),(217/400),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(851/1600),(217/400),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(417/800),(851/1600),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(851/1600),(217/400),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
