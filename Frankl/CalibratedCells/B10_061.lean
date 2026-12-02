import Frankl.CalibratedCells.B10_060

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_061 : Rect CalibratedAt ⟨(17/40),(9/20),.linear⟩ ⟨(2123/81920),(2083/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(69/160),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(69/160),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(69/160),(7/16),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(69/160),(7/16),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(7/16),(71/160),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(71/160),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(71/160),(9/20),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(71/160),(9/20),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
