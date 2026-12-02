import Frankl.CalibratedCells.B20_063

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_064 : Rect CalibratedAt ⟨(1/2),(67/100),.circle⟩ ⟨(6149/20480),(2/5),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(6149/20480),(26639/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(217/400),.circle⟩) (R := ⟨(26639/81920),(14341/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(6149/20480),(26639/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(26639/81920),(14341/40960),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(14341/40960),(6145/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(14341/40960),(6145/16384),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(1/2),(417/800),.circle⟩) (R := ⟨(6145/16384),(2/5),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(417/800),(217/400),.circle⟩) (R := ⟨(6145/16384),(2/5),.baseline⟩) (by decide +kernel))))
    (rect_join_right (calibrated_cell (S := ⟨(217/400),(117/200),.circle⟩) (R := ⟨(14341/40960),(6145/16384),.baseline⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(6145/16384),(2/5),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(6145/16384),(2/5),.baseline⟩) (by decide +kernel))))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(6149/20480),(26639/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(26639/81920),(14341/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(6149/20480),(26639/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(26639/81920),(14341/40960),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(14341/40960),(6145/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(6145/16384),(2/5),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(14341/40960),(6145/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(6145/16384),(2/5),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
