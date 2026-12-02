import Frankl.CalibratedCells.B10_094

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_095 : Rect CalibratedAt ⟨(2/5),(9/20),.linear⟩ ⟨(2063/20480),(6169/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(2063/20480),(18547/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(18547/163840),(2059/16384),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(2063/20480),(18547/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(18547/163840),(2059/16384),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(2059/16384),(22633/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(22633/163840),(6169/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(2059/16384),(22633/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(22633/163840),(6169/40960),.baseline⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(2063/20480),(18547/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(18547/163840),(2059/16384),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(2063/20480),(2059/16384),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(2059/16384),(6169/40960),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(2059/16384),(6169/40960),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
