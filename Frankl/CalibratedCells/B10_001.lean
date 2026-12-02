import Frankl.CalibratedCells.B10_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_001 : Rect CalibratedAt ⟨(257/640),(129/320),.linear⟩ ⟨(1/1024),(2683/655360),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(257/640),(1029/2560),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(257/640),(1029/2560),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1029/2560),(103/256),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1029/2560),(103/256),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(257/640),(103/256),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(103/256),(1031/2560),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(103/256),(1031/2560),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1031/2560),(129/320),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1031/2560),(129/320),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(103/256),(129/320),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(257/640),(103/256),.linear⟩) (R := ⟨(3323/1310720),(8689/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(257/640),(103/256),.linear⟩) (R := ⟨(8689/2621440),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(103/256),(129/320),.linear⟩) (R := ⟨(3323/1310720),(8689/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(103/256),(129/320),.linear⟩) (R := ⟨(8689/2621440),(2683/655360),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
