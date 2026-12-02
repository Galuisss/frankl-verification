import Frankl.CalibratedCells.B10_080

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_081 : Rect CalibratedAt ⟨(19/40),(77/160),.linear⟩ ⟨(2363/327680),(2203/163840),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(19/40),(153/320),.linear⟩) (R := ⟨(2363/327680),(6769/655360),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(153/320),.linear⟩) (R := ⟨(6769/655360),(2203/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(153/320),(77/160),.linear⟩) (R := ⟨(2363/327680),(6769/655360),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(153/320),(77/160),.linear⟩) (R := ⟨(6769/655360),(2203/163840),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
