import Frankl.CalibratedCells.B10_003

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_004 : Rect CalibratedAt ⟨(259/640),(13/32),.linear⟩ ⟨(1/1024),(2683/655360),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(259/640),(1037/2560),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(259/640),(1037/2560),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1037/2560),(519/1280),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1037/2560),(519/1280),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(259/640),(519/1280),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(519/1280),(1039/2560),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/1280),(1039/2560),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1039/2560),(13/32),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1039/2560),(13/32),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(519/1280),(13/32),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(259/640),(519/1280),.linear⟩) (R := ⟨(3323/1310720),(8689/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(259/640),(519/1280),.linear⟩) (R := ⟨(8689/2621440),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(519/1280),(13/32),.linear⟩) (R := ⟨(3323/1310720),(8689/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(519/1280),(13/32),.linear⟩) (R := ⟨(8689/2621440),(2683/655360),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
