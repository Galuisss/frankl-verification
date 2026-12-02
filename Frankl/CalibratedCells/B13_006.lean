import Frankl.CalibratedCells.B13_005

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB13_006 : Rect CalibratedAt ⟨(2/5),(1/2),.linear⟩ ⟨(301/400),(167/200),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(17/40),.linear⟩) (R := ⟨(301/400),(1237/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(17/40),.linear⟩) (R := ⟨(1237/1600),(127/160),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(17/40),(9/20),.linear⟩) (R := ⟨(301/400),(1237/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(9/20),.linear⟩) (R := ⟨(1237/1600),(127/160),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(2/5),(17/40),.linear⟩) (R := ⟨(127/160),(167/200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(9/20),.linear⟩) (R := ⟨(127/160),(167/200),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(301/400),(127/160),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(301/400),(127/160),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(9/20),(1/2),.linear⟩) (R := ⟨(127/160),(167/200),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
