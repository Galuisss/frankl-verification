import Frankl.CalibratedCells.B20_007

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_008 : Rect CalibratedAt ⟨(337/640),(851/1600),.circle⟩ ⟨(1/1024),(2363/327680),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(337/640),(6757/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(337/640),(6757/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(6757/12800),(3387/6400),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(6757/12800),(3387/6400),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(337/640),(3387/6400),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(3387/6400),(6791/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(3387/6400),(6791/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(6791/12800),(851/1600),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(6791/12800),(851/1600),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(3387/6400),(851/1600),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(337/640),(851/1600),.circle⟩) (R := ⟨(2683/655360),(2363/327680),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
