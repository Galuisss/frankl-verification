import Frankl.CalibratedCells.B23_007

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_008 : Rect CalibratedAt ⟨(251/400),(519/800),.circle⟩ ⟨(67/100),(221/320),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(251/400),(81/128),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(81/128),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(81/128),(1021/1600),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(81/128),(1021/1600),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(251/400),(81/128),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(81/128),(1021/1600),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(1021/1600),(4101/6400),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4101/6400),(2059/3200),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(1021/1600),(2059/3200),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2059/3200),(827/1280),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(827/1280),(519/800),.circle⟩) (R := ⟨(67/100),(4321/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(2059/3200),(827/1280),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(827/1280),(519/800),.circle⟩) (R := ⟨(4321/6400),(2177/3200),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (calibrated_cell (S := ⟨(1021/1600),(2059/3200),.circle⟩) (R := ⟨(2177/3200),(221/320),.baseline⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(2059/3200),(519/800),.circle⟩) (R := ⟨(2177/3200),(4387/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2059/3200),(519/800),.circle⟩) (R := ⟨(4387/6400),(221/320),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
