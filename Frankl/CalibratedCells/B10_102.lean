import Frankl.CalibratedCells.B10_101

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_102 : Rect CalibratedAt ⟨(2/5),(17/40),.linear⟩ ⟨(14341/40960),(2/5),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(14341/40960),(59407/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(14341/40960),(59407/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(59407/163840),(6145/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(59407/163840),(6145/16384),.baseline⟩) (by decide +kernel))))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(14341/40960),(59407/163840),.baseline⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(59407/163840),(6145/16384),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(59407/163840),(6145/16384),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(6145/16384),(63493/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(6145/16384),(63493/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(63493/163840),(129029/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(129029/327680),(2/5),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(63493/163840),(2/5),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(6145/16384),(63493/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(6145/16384),(63493/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(63493/163840),(2/5),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(63493/163840),(2/5),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
