import Frankl.CalibratedCells.B20_060

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_061 : Rect CalibratedAt ⟨(117/200),(67/100),.circle⟩ ⟨(2083/40960),(2063/20480),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(117/200),(97/160),.circle⟩) (R := ⟨(6209/81920),(2063/20480),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(97/160),(251/400),.circle⟩) (R := ⟨(6209/81920),(2063/20480),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(2083/40960),(2075/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(2075/32768),(6209/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(6209/81920),(2063/20480),.baseline⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(6209/81920),(14461/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(14461/163840),(2063/20480),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
