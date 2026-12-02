import Frankl.CalibratedCells.B10_093

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_094 : Rect CalibratedAt ⟨(9/20),(1/2),.linear⟩ ⟨(2083/40960),(2063/20480),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(6209/81920),(14461/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(14461/163840),(2063/20480),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(6209/81920),(2063/20480),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(19/40),(39/80),.linear⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(39/80),.linear⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(6209/81920),(2063/20480),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
