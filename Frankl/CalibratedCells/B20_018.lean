import Frankl.CalibratedCells.B20_017

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_018 : Rect CalibratedAt ⟨(177/320),(1787/3200),.circle⟩ ⟨(1/1024),(2363/327680),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(177/320),(7097/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(177/320),(7097/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7097/12800),(3557/6400),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7097/12800),(3557/6400),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(177/320),(3557/6400),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(3557/6400),(7131/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(3557/6400),(7131/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7131/12800),(1787/3200),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7131/12800),(1787/3200),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(3557/6400),(1787/3200),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(177/320),(3557/6400),.circle⟩) (R := ⟨(2683/655360),(2363/327680),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(3557/6400),(1787/3200),.circle⟩) (R := ⟨(2683/655360),(2363/327680),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
