import Frankl.CalibratedCells.B10_096

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_097 : Rect CalibratedAt ⟨(9/20),(1/2),.linear⟩ ⟨(2063/20480),(2053/10240),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(2063/20480),(2059/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(2059/16384),(6169/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(2063/20480),(2059/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(2059/16384),(6169/40960),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(6169/40960),(14381/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(19/40),.linear⟩) (R := ⟨(14381/81920),(2053/10240),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(6169/40960),(14381/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(14381/81920),(2053/10240),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
