import Frankl.CalibratedCells.B10_103

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_104 : Rect CalibratedAt ⟨(9/20),(1/2),.linear⟩ ⟨(6149/20480),(2/5),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(6149/20480),(26639/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(6149/20480),(26639/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(26639/81920),(14341/40960),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(26639/81920),(14341/40960),.baseline⟩) (by decide +kernel))))
    (rect_join_right (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(6149/20480),(26639/81920),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(26639/81920),(14341/40960),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(14341/40960),(59407/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(59407/163840),(6145/16384),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(14341/40960),(6145/16384),.baseline⟩) (by decide +kernel)))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(6145/16384),(63493/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(37/80),.linear⟩) (R := ⟨(63493/163840),(2/5),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(6145/16384),(63493/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(37/80),(19/40),.linear⟩) (R := ⟨(63493/163840),(2/5),.baseline⟩) (by decide +kernel)))))
    (rect_join_right (calibrated_cell (S := ⟨(19/40),(1/2),.linear⟩) (R := ⟨(14341/40960),(6145/16384),.baseline⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(19/40),(39/80),.linear⟩) (R := ⟨(6145/16384),(2/5),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(6145/16384),(2/5),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
