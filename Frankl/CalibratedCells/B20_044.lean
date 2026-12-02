import Frankl.CalibratedCells.B20_043

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_044 : Rect CalibratedAt ⟨(97/160),(251/400),.circle⟩ ⟨(2203/163840),(2123/81920),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(97/160),(987/1600),.circle⟩) (R := ⟨(2203/163840),(6449/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(97/160),(987/1600),.circle⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(987/1600),(251/400),.circle⟩) (R := ⟨(2203/163840),(6449/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(987/1600),(251/400),.circle⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
