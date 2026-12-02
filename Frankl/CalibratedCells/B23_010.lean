import Frankl.CalibratedCells.B23_009

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_010 : Rect CalibratedAt ⟨(519/800),(211/320),.circle⟩ ⟨(67/100),(221/320),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(519/800),(4169/6400),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4169/6400),(2093/3200),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(519/800),(4169/6400),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4169/6400),(2093/3200),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2093/3200),(4203/6400),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4203/6400),(211/320),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(2093/3200),(4203/6400),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4203/6400),(211/320),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(519/800),(4169/6400),.circle⟩) (R := ⟨(2177/3200),(4387/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4169/6400),(2093/3200),.circle⟩) (R := ⟨(2177/3200),(4387/6400),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(519/800),(2093/3200),.circle⟩) (R := ⟨(4387/6400),(221/320),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2093/3200),(4203/6400),.circle⟩) (R := ⟨(2177/3200),(4387/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4203/6400),(211/320),.circle⟩) (R := ⟨(2177/3200),(4387/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(2093/3200),(4203/6400),.circle⟩) (R := ⟨(4387/6400),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4203/6400),(211/320),.circle⟩) (R := ⟨(4387/6400),(221/320),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
