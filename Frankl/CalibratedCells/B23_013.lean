import Frankl.CalibratedCells.B23_012

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_013 : Rect CalibratedAt ⟨(519/800),(67/100),.circle⟩ ⟨(221/320),(569/800),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(519/800),(2093/3200),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2093/3200),(211/320),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(519/800),(2093/3200),.circle⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2093/3200),(211/320),.circle⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(211/320),(2127/3200),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2127/3200),(4271/6400),.circle⟩) (R := ⟨(221/320),(4453/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4271/6400),(67/100),.circle⟩) (R := ⟨(221/320),(4453/6400),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(2127/3200),(67/100),.circle⟩) (R := ⟨(4453/6400),(2243/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(211/320),(2127/3200),.circle⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(2127/3200),(67/100),.circle⟩) (R := ⟨(2243/3200),(4519/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2127/3200),(67/100),.circle⟩) (R := ⟨(4519/6400),(569/800),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
