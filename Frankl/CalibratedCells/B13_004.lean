import Frankl.CalibratedCells.B13_003

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB13_004 : Rect CalibratedAt ⟨(19/40),(1/2),.linear⟩ ⟨(67/100),(569/800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(19/40),(77/160),.linear⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(77/160),(39/80),.linear⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(19/40),(77/160),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(77/160),(39/80),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(39/80),(79/160),.linear⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(79/160),(1/2),.linear⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(39/80),(79/160),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(79/160),(1/2),.linear⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(19/40),(77/160),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(77/160),(39/80),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(19/40),(39/80),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
