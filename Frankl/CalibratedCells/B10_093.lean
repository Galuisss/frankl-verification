import Frankl.CalibratedCells.B10_092

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_093 : Rect CalibratedAt ⟨(19/40),(1/2),.linear⟩ ⟨(2123/81920),(2083/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(19/40),(39/80),.linear⟩) (R := ⟨(2123/81920),(6289/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(19/40),(39/80),.linear⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(2123/81920),(6289/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(39/80),(1/2),.linear⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
