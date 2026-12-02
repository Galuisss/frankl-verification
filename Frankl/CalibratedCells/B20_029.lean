import Frankl.CalibratedCells.B20_028

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_029 : Rect CalibratedAt ⟨(217/400),(117/200),.circle⟩ ⟨(2123/81920),(2083/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(2123/81920),(6289/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(217/400),(451/800),.circle⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(2123/81920),(6289/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(451/800),(117/200),.circle⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
