import Frankl.CalibratedCells.B20_021

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB20_022 : Rect CalibratedAt ⟨(451/800),(1821/3200),.circle⟩ ⟨(1/1024),(2363/327680),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(451/800),(7233/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(451/800),(7233/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7233/12800),(145/256),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7233/12800),(145/256),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(451/800),(145/256),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(145/256),(7267/12800),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(145/256),(7267/12800),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(7267/12800),(1821/3200),.circle⟩) (R := ⟨(1/1024),(4603/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(7267/12800),(1821/3200),.circle⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(145/256),(1821/3200),.circle⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel))))
    (rect_join_left (calibrated_cell (S := ⟨(451/800),(145/256),.circle⟩) (R := ⟨(2683/655360),(2363/327680),.baseline⟩) (by decide +kernel))
    (rect_join_right (calibrated_cell (S := ⟨(145/256),(1821/3200),.circle⟩) (R := ⟨(2683/655360),(7409/1310720),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(145/256),(1821/3200),.circle⟩) (R := ⟨(7409/1310720),(2363/327680),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
