import Frankl.CalibratedCells.B23_013

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB23_014 : Rect CalibratedAt ⟨(251/400),(67/100),.circle⟩ ⟨(569/800),(301/400),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(569/800),(1171/1600),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(251/400),(1021/1600),.circle⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1021/1600),(519/800),.circle⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(569/800),(2309/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(2309/3200),(1171/1600),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (calibrated_cell (S := ⟨(211/320),(2127/3200),.circle⟩) (R := ⟨(569/800),(2309/3200),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2127/3200),(67/100),.circle⟩) (R := ⟨(569/800),(2309/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (calibrated_cell (S := ⟨(211/320),(2127/3200),.circle⟩) (R := ⟨(2309/3200),(1171/1600),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2127/3200),(67/100),.circle⟩) (R := ⟨(2309/3200),(1171/1600),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (calibrated_cell (S := ⟨(519/800),(211/320),.circle⟩) (R := ⟨(1171/1600),(301/400),.baseline⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(1171/1600),(95/128),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(211/320),(67/100),.circle⟩) (R := ⟨(95/128),(301/400),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
