import Frankl.CalibratedCells.B10_095

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_096 : Rect CalibratedAt ⟨(2/5),(9/20),.linear⟩ ⟨(6169/40960),(2053/10240),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(6169/40960),(26719/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(26719/163840),(14381/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(6169/40960),(26719/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(26719/163840),(14381/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(14381/81920),(6161/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(6161/32768),(2053/10240),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(14381/81920),(6161/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(6161/32768),(2053/10240),.baseline⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(6169/40960),(14381/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(6169/40960),(14381/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(14381/81920),(2053/10240),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(14381/81920),(2053/10240),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
