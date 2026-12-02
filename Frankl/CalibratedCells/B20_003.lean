import Frankl.CalibratedCells.B20_002

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_003 : Rect CalibratedAt ⟨(817/1600),(1651/3200),.circle⟩ ⟨(1/1024),(2363/327680),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(817/1600),(6553/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(817/1600),(6553/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(6553/12800),(657/1280),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(6553/12800),(657/1280),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(817/1600),(657/1280),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(657/1280),(6587/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(657/1280),(6587/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(6587/12800),(1651/3200),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(6587/12800),(1651/3200),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(657/1280),(1651/3200),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(817/1600),(1651/3200),.circle⟩) (R := ⟨(2683/655360),(2363/327680),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
