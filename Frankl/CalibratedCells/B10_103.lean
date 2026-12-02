import Frankl.CalibratedCells.B10_102

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_103 : Rect CalibratedAt ⟨(17/40),(9/20),.linear⟩ ⟨(14341/40960),(2/5),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(14341/40960),(59407/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(59407/163840),(6145/16384),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(14341/40960),(59407/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(59407/163840),(6145/16384),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(6145/16384),(63493/163840),.baseline⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(17/40),(69/160),.linear⟩) (R := ⟨(63493/163840),(2/5),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(69/160),(7/16),.linear⟩) (R := ⟨(63493/163840),(2/5),.baseline⟩) (by decide +kernel))))
    (rect_join_right (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(6145/16384),(63493/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(63493/163840),(2/5),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
