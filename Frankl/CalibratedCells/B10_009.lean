import Frankl.CalibratedCells.B10_008

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_009 : Rect CalibratedAt ⟨(13/32),(131/320),.linear⟩ ⟨(2683/655360),(2363/327680),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(13/32),(261/640),.linear⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(261/640),.linear⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(261/640),(131/320),.linear⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(261/640),(131/320),.linear⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
