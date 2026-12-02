import Frankl.CalibratedCells.B13_002

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB13_003 : Rect CalibratedAt ⟨(9/20),(19/40),.linear⟩ ⟨(67/100),(569/800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(73/160),.linear⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(73/160),.linear⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(73/160),(37/80),.linear⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(73/160),(37/80),.linear⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(9/20),(73/160),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(73/160),(37/80),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(37/80),(15/32),.linear⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(15/32),.linear⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(15/32),(19/40),.linear⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(15/32),(19/40),.linear⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(37/80),(15/32),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(15/32),(19/40),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(9/20),(73/160),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(73/160),(37/80),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(9/20),(73/160),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(73/160),(37/80),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(37/80),(15/32),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(15/32),(19/40),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
