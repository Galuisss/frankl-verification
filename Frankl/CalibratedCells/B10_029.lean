import Frankl.CalibratedCells.B10_028

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_029 : Rect CalibratedAt ⟨(33/80),(17/40),.linear⟩ ⟨(2203/163840),(2123/81920),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(33/80),(133/320),.linear⟩) (R := ⟨(2203/163840),(2171/131072),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(33/80),(133/320),.linear⟩) (R := ⟨(2171/131072),(6449/327680),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(133/320),(67/160),.linear⟩) (R := ⟨(2203/163840),(6449/327680),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(33/80),(67/160),.linear⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(67/160),(27/64),.linear⟩) (R := ⟨(2203/163840),(6449/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(27/64),(17/40),.linear⟩) (R := ⟨(2203/163840),(6449/327680),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(67/160),(17/40),.linear⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
