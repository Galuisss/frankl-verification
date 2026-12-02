import Frankl.CalibratedCells.B12_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB13_000 : Rect CalibratedAt ⟨(2/5),(17/40),.linear⟩ ⟨(67/100),(569/800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
