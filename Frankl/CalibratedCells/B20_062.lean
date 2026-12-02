import Frankl.CalibratedCells.B20_061

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_062 : Rect CalibratedAt ⟨(1/2),(67/100),.circle⟩ ⟨(2063/20480),(2053/10240),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(2063/20480),(2059/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(2059/16384),(6169/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(2063/20480),(2059/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(2059/16384),(6169/40960),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(6169/40960),(14381/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(14381/81920),(2053/10240),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(6169/40960),(14381/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(14381/81920),(2053/10240),.baseline⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(2063/20480),(2059/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(2059/16384),(6169/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(2063/20480),(2059/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(2059/16384),(6169/40960),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(6169/40960),(14381/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(14381/81920),(2053/10240),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(6169/40960),(14381/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(14381/81920),(2053/10240),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
