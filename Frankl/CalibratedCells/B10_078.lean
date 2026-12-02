import Frankl.CalibratedCells.B10_077

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_078 : Rect CalibratedAt ⟨(9/20),(19/40),.linear⟩ ⟨(2123/81920),(2083/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(73/160),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(73/160),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(73/160),(37/80),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(73/160),(37/80),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(37/80),(15/32),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(15/32),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(15/32),(19/40),.linear⟩) (R := ⟨(2123/81920),(6289/163840),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
