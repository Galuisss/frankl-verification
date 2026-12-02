import Frankl.CalibratedCells.B20_025

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_026 : Rect CalibratedAt ⟨(371/640),(117/200),.circle⟩ ⟨(1/1024),(2363/327680),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(371/640),(7437/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(371/640),(7437/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7437/12800),(3727/6400),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7437/12800),(3727/6400),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(371/640),(3727/6400),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(3727/6400),(7471/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(3727/6400),(7471/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7471/12800),(117/200),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7471/12800),(117/200),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(3727/6400),(117/200),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(371/640),(3727/6400),.circle⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(371/640),(3727/6400),.circle⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(3727/6400),(117/200),.circle⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(3727/6400),(117/200),.circle⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
