import Frankl.CalibratedCells.B10_006

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_007 : Rect CalibratedAt ⟨(13/32),(261/640),.linear⟩ ⟨(1/1024),(2683/655360),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(13/32),(1041/2560),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(1041/2560),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1041/2560),(521/1280),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1041/2560),(521/1280),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(13/32),(521/1280),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(521/1280),(1043/2560),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(521/1280),(1043/2560),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1043/2560),(261/640),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1043/2560),(261/640),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(521/1280),(261/640),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(13/32),(521/1280),.linear⟩) (R := ⟨(3323/1310720),(8689/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(521/1280),.linear⟩) (R := ⟨(8689/2621440),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(521/1280),(261/640),.linear⟩) (R := ⟨(3323/1310720),(8689/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(521/1280),(261/640),.linear⟩) (R := ⟨(8689/2621440),(2683/655360),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
