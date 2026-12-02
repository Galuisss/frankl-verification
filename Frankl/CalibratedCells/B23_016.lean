import Frankl.CalibratedCells.B23_015

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_016 : Rect CalibratedAt ⟨(1/2),(67/100),.circle⟩ ⟨(167/200),1,.baseline⟩ :=
  (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1/2),(117/200),.circle⟩) (R := ⟨(167/200),(367/400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1/2),(117/200),.circle⟩) (R := ⟨(367/400),1,.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(117/200),(251/400),.circle⟩) (R := ⟨(167/200),(367/400),.baseline⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(167/200),(701/800),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(67/100),.circle⟩) (R := ⟨(701/800),(367/400),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(117/200),(67/100),.circle⟩) (R := ⟨(367/400),1,.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
