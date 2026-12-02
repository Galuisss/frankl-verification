import Frankl.CalibratedCells.B20_047

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_048 : Rect CalibratedAt ⟨(251/400),(1021/1600),.circle⟩ ⟨(2363/327680),(2203/163840),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(251/400),(81/128),.circle⟩) (R := ⟨(2363/327680),(6769/655360),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(81/128),.circle⟩) (R := ⟨(6769/655360),(2203/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(81/128),(1021/1600),.circle⟩) (R := ⟨(2363/327680),(6769/655360),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(81/128),(1021/1600),.circle⟩) (R := ⟨(6769/655360),(2203/163840),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
