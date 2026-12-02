import Frankl.CalibratedCells.B10_069

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_070 : Rect CalibratedAt ⟨(9/20),(37/80),.linear⟩ ⟨(2203/163840),(2123/81920),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(9/20),(73/160),.linear⟩) (R := ⟨(2203/163840),(6449/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(9/20),(73/160),.linear⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(73/160),(37/80),.linear⟩) (R := ⟨(2203/163840),(6449/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(73/160),(37/80),.linear⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
