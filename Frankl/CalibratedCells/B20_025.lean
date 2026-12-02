import Frankl.CalibratedCells.B20_024

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_025 : Rect CalibratedAt ⟨(919/1600),(371/640),.circle⟩ ⟨(1/1024),(2363/327680),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(919/1600),(7369/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(919/1600),(7369/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7369/12800),(3693/6400),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7369/12800),(3693/6400),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(919/1600),(3693/6400),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(3693/6400),(7403/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(3693/6400),(7403/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7403/12800),(371/640),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7403/12800),(371/640),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(3693/6400),(371/640),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(919/1600),(3693/6400),.circle⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(919/1600),(3693/6400),.circle⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(3693/6400),(371/640),.circle⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(3693/6400),(371/640),.circle⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
