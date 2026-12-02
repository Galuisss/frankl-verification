import Frankl.CalibratedCells.B20_059

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_060 : Rect CalibratedAt ⟨(251/400),(67/100),.circle⟩ ⟨(2123/81920),(2083/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(2123/81920),(6289/163840),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(2123/81920),(6289/163840),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(251/400),(519/800),.circle⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(2123/81920),(2107/65536),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(2107/65536),(6289/163840),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(519/800),(67/100),.circle⟩) (R := ⟨(6289/163840),(2083/40960),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
