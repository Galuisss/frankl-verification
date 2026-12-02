import Frankl.CalibratedCells.B10_098

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_099 : Rect CalibratedAt ⟨(2/5),(9/20),.linear⟩ ⟨(2051/8192),(6149/20480),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(2051/8192),(43063/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(43063/163840),(22553/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(2051/8192),(43063/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(43063/163840),(22553/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(22553/81920),(47149/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(47149/163840),(6149/20480),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(22553/81920),(47149/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(47149/163840),(6149/20480),.baseline⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(2051/8192),(22553/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(2051/8192),(22553/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(22553/81920),(47149/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(47149/163840),(6149/20480),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(22553/81920),(6149/20480),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
