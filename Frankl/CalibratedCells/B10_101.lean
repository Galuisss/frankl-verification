import Frankl.CalibratedCells.B10_100

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_101 : Rect CalibratedAt ⟨(2/5),(9/20),.linear⟩ ⟨(6149/20480),(14341/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(6149/20480),(10247/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(10247/32768),(26639/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(6149/20480),(10247/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(10247/32768),(26639/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(33/80),.linear⟩) (R := ⟨(26639/81920),(55321/163840),.baseline⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(55321/163840),(14341/40960),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(55321/163840),(14341/40960),.baseline⟩) (by decide +kernel))))
    (rect_join_right (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(26639/81920),(55321/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(17/40),.linear⟩) (R := ⟨(55321/163840),(14341/40960),.baseline⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(6149/20480),(10247/32768),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(10247/32768),(26639/81920),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(6149/20480),(26639/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(26639/81920),(55321/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(17/40),(7/16),.linear⟩) (R := ⟨(55321/163840),(14341/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(26639/81920),(55321/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7/16),(9/20),.linear⟩) (R := ⟨(55321/163840),(14341/40960),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
