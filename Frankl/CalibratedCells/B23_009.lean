import Frankl.CalibratedCells.B23_008

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_009 : Rect CalibratedAt ⟨(251/400),(519/800),.circle⟩ ⟨(221/320),(569/800),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(251/400),(81/128),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(81/128),(1021/1600),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(1021/1600),(2059/3200),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2059/3200),(519/800),.circle⟩) (R := ⟨(221/320),(2243/3200),.baseline⟩) (by decide +kernel)))
    (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(2243/3200),(569/800),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
