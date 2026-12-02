import Frankl.CalibratedCells.B20_011

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_012 : Rect CalibratedAt ⟨(851/1600),(217/400),.circle⟩ ⟨(2363/327680),(2203/163840),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(851/1600),(1719/3200),.circle⟩) (R := ⟨(2363/327680),(6769/655360),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(851/1600),(1719/3200),.circle⟩) (R := ⟨(6769/655360),(2203/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1719/3200),(217/400),.circle⟩) (R := ⟨(2363/327680),(6769/655360),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1719/3200),(217/400),.circle⟩) (R := ⟨(6769/655360),(2203/163840),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
