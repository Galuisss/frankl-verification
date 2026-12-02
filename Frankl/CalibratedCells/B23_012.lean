import Frankl.CalibratedCells.B23_011

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_012 : Rect CalibratedAt ⟨(211/320),(67/100),.circle⟩ ⟨(2177/3200),(221/320),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(211/320),(4237/6400),.circle⟩) (R := ⟨(2177/3200),(4387/6400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4237/6400),(2127/3200),.circle⟩) (R := ⟨(2177/3200),(4387/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(211/320),(4237/6400),.circle⟩) (R := ⟨(4387/6400),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4237/6400),(2127/3200),.circle⟩) (R := ⟨(4387/6400),(221/320),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2127/3200),(4271/6400),.circle⟩) (R := ⟨(2177/3200),(8741/12800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2127/3200),(4271/6400),.circle⟩) (R := ⟨(8741/12800),(4387/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(4271/6400),(67/100),.circle⟩) (R := ⟨(2177/3200),(8741/12800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4271/6400),(67/100),.circle⟩) (R := ⟨(8741/12800),(4387/6400),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(2127/3200),(4271/6400),.circle⟩) (R := ⟨(4387/6400),(221/320),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(4271/6400),(67/100),.circle⟩) (R := ⟨(4387/6400),(221/320),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
