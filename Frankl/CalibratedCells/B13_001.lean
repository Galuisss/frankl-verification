import Frankl.CalibratedCells.B13_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB13_001 : Rect CalibratedAt ⟨(17/40),(9/20),.linear⟩ ⟨(67/100),(569/800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(69/160),.linear⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(69/160),.linear⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(69/160),(7/16),.linear⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(69/160),(7/16),.linear⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(17/40),(69/160),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(69/160),(7/16),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(7/16),(71/160),.linear⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(71/160),.linear⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(71/160),(9/20),.linear⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(71/160),(9/20),.linear⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(7/16),(71/160),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(71/160),(9/20),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(17/40),(69/160),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(69/160),(7/16),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(17/40),(69/160),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(69/160),(7/16),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(7/16),(71/160),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(71/160),(9/20),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(7/16),(71/160),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(71/160),(9/20),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
