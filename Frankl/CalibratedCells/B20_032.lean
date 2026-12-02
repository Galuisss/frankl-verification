import Frankl.CalibratedCells.B20_031

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_032 : Rect CalibratedAt ⟨(1889/3200),(953/1600),.circle⟩ ⟨(1/1024),(2363/327680),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1889/3200),(7573/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1889/3200),(7573/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7573/12800),(759/1280),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7573/12800),(759/1280),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(1889/3200),(759/1280),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(759/1280),(7607/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(759/1280),(7607/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7607/12800),(953/1600),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7607/12800),(953/1600),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(759/1280),(953/1600),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(1889/3200),(759/1280),.circle⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1889/3200),(759/1280),.circle⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(759/1280),(953/1600),.circle⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(759/1280),(953/1600),.circle⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
