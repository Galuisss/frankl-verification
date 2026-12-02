import Frankl.CalibratedCells.B20_026

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_027 : Rect CalibratedAt ⟨(919/1600),(117/200),.circle⟩ ⟨(2363/327680),(2203/163840),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(919/1600),(371/640),.circle⟩) (R := ⟨(2363/327680),(6769/655360),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(919/1600),(371/640),.circle⟩) (R := ⟨(6769/655360),(2203/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(371/640),(117/200),.circle⟩) (R := ⟨(2363/327680),(6769/655360),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(371/640),(117/200),.circle⟩) (R := ⟨(6769/655360),(2203/163840),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
