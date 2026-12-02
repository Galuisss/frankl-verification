import Frankl.CalibratedCells.B10_091

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_092 : Rect CalibratedAt ⟨(39/80),(1/2),.linear⟩ ⟨(2203/163840),(2123/81920),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(39/80),(79/160),.linear⟩) (R := ⟨(2203/163840),(6449/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(39/80),(79/160),.linear⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(79/160),(1/2),.linear⟩) (R := ⟨(2203/163840),(6449/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(79/160),(1/2),.linear⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
