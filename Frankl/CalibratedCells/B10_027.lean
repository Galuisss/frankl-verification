import Frankl.CalibratedCells.B10_026

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_027 : Rect CalibratedAt ⟨(27/64),(17/40),.linear⟩ ⟨(2683/655360),(2363/327680),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(27/64),(271/640),.linear⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(27/64),(271/640),.linear⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(271/640),(17/40),.linear⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(271/640),(17/40),.linear⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
