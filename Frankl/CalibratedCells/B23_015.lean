import Frankl.CalibratedCells.B23_014

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_015 : Rect CalibratedAt ⟨(117/200),(67/100),.circle⟩ ⟨(301/400),(167/200),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(301/400),(127/160),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(301/400),(127/160),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(127/160),(167/200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(301/400),(1237/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(1237/1600),(127/160),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(301/400),(1237/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(301/400),(1237/1600),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(1237/1600),(127/160),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(127/160),(167/200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(127/160),(167/200),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
