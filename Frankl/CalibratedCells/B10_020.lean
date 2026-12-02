import Frankl.CalibratedCells.B10_019

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_020 : Rect CalibratedAt ⟨(133/320),(67/160),.linear⟩ ⟨(2683/655360),(2363/327680),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(133/320),(267/640),.linear⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(133/320),(267/640),.linear⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(267/640),(67/160),.linear⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(267/640),(67/160),.linear⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
