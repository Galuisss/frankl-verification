import Frankl.CalibratedCells.B23_004

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_005 : Rect CalibratedAt ⟨(117/200),(97/160),.circle⟩ ⟨(67/100),(569/800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(117/200),(1889/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1889/3200),(953/1600),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(117/200),(1889/3200),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1889/3200),(953/1600),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(953/1600),(1923/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1923/3200),(97/160),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(953/1600),(1923/3200),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1923/3200),(97/160),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (calibrated_cell (S := ⟨(117/200),(953/1600),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(953/1600),(97/160),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
