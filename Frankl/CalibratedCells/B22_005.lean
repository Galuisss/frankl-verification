import Frankl.CalibratedCells.B22_004

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB22_005 : Rect CalibratedAt ⟨(251/400),(67/100),.circle⟩ ⟨(251/400),(519/800),.circle⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(251/400),(1021/1600),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(251/400),(1021/1600),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(1021/1600),(519/800),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(1021/1600),(519/800),.circle⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(251/400),(1021/1600),.circle⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(251/400),(81/128),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(81/128),(1021/1600),.circle⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(1021/1600),(2059/3200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(2059/3200),(519/800),.circle⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(1021/1600),(2059/3200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(2059/3200),(519/800),.circle⟩) (by decide +kernel))))))

end Frankl.Numerics
