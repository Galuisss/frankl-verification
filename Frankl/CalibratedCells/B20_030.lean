import Frankl.CalibratedCells.B20_029

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_030 : Rect CalibratedAt ⟨(1/2),(117/200),.circle⟩ ⟨(2083/40960),(2063/20480),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(6209/81920),(2063/20480),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(6209/81920),(2063/20480),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(6209/81920),(2063/20480),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(6209/81920),(2063/20480),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
