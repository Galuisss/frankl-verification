import Frankl.CalibratedCells.B23_005

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_006 : Rect CalibratedAt ⟨(97/160),(251/400),.circle⟩ ⟨(67/100),(569/800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(97/160),(1957/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1957/3200),(987/1600),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(97/160),(1957/3200),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1957/3200),(987/1600),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(987/1600),(1991/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(1991/3200),(251/400),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1991/3200),(251/400),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(987/1600),(1991/3200),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1991/3200),(251/400),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(97/160),(987/1600),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(97/160),(987/1600),.circle⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(987/1600),(1991/3200),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1991/3200),(251/400),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(987/1600),(251/400),.circle⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
