import Frankl.CalibratedCells.B20_062

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_063 : Rect CalibratedAt ⟨(1/2),(67/100),.circle⟩ ⟨(2053/10240),(6149/20480),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(2053/10240),(18467/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(18467/81920),(2051/8192),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(2053/10240),(18467/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(18467/81920),(2051/8192),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(2051/8192),(22553/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(22553/81920),(6149/20480),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(2051/8192),(22553/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(22553/81920),(6149/20480),.baseline⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(2053/10240),(18467/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(18467/81920),(2051/8192),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(2053/10240),(18467/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(18467/81920),(2051/8192),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(2051/8192),(22553/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(22553/81920),(6149/20480),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(2051/8192),(22553/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(22553/81920),(6149/20480),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
