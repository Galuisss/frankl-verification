import Frankl.CalibratedCells.B10_029

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_030 : Rect CalibratedAt ⟨(2/5),(17/40),.linear⟩ ⟨(2123/81920),(2083/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(6289/163840),(14621/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(14621/327680),(2083/40960),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
