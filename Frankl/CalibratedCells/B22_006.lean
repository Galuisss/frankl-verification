import Frankl.CalibratedCells.B22_005

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB22_006 : Rect CalibratedAt ⟨(251/400),(67/100),.circle⟩ ⟨(519/800),(67/100),.circle⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(519/800),(211/320),.circle⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(519/800),(2093/3200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(2093/3200),(211/320),.circle⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(211/320),(2127/3200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(2127/3200),(67/100),.circle⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(211/320),(2127/3200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(2127/3200),(67/100),.circle⟩) (by decide +kernel)))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(519/800),(2093/3200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(2093/3200),(211/320),.circle⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(519/800),(2093/3200),.circle⟩) (by decide +kernel))
    (rect_join_left (calibrated_cell (S := ⟨(211/320),(2127/3200),.circle⟩) (R := ⟨(2093/3200),(211/320),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2127/3200),(67/100),.circle⟩) (R := ⟨(2093/3200),(211/320),.circle⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(519/800),(2093/3200),.circle⟩) (R := ⟨(211/320),(2127/3200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2093/3200),(211/320),.circle⟩) (R := ⟨(211/320),(2127/3200),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(519/800),(2093/3200),.circle⟩) (R := ⟨(2127/3200),(67/100),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2093/3200),(211/320),.circle⟩) (R := ⟨(2127/3200),(67/100),.circle⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(211/320),(2127/3200),.circle⟩) (R := ⟨(211/320),(2127/3200),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2127/3200),(67/100),.circle⟩) (R := ⟨(211/320),(2127/3200),.circle⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(211/320),(2127/3200),.circle⟩) (R := ⟨(2127/3200),(67/100),.circle⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2127/3200),(67/100),.circle⟩) (R := ⟨(2127/3200),(67/100),.circle⟩) (by decide +kernel)))))))

end Frankl.Numerics
