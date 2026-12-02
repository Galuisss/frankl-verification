import Frankl.CalibratedCells.B10_061

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_062 : Rect CalibratedAt ⟨(2/5),(9/20),.linear⟩ ⟨(2083/40960),(2063/20480),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(6209/81920),(14461/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(14461/163840),(2063/20480),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(6209/81920),(14461/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(14461/163840),(2063/20480),.baseline⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(6209/81920),(14461/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(14461/163840),(2063/20480),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(6209/81920),(14461/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(14461/163840),(2063/20480),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
