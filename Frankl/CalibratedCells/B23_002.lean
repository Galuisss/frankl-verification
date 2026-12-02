import Frankl.CalibratedCells.B23_001

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_002 : Rect CalibratedAt ⟨(217/400),(117/200),.circle⟩ ⟨(67/100),(569/800),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(217/400),(1753/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1753/3200),(177/320),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(217/400),(177/320),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(177/320),(1787/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1787/3200),(451/800),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(177/320),(451/800),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(217/400),(177/320),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(177/320),(451/800),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(451/800),(1821/3200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1821/3200),(919/1600),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(451/800),(919/1600),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(919/1600),(371/640),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(371/640),(117/200),.circle⟩) (R := ⟨(67/100),(2177/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(919/1600),(117/200),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(451/800),(919/1600),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(919/1600),(117/200),.circle⟩) (R := ⟨(221/320),(569/800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
