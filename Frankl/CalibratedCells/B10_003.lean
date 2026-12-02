import Frankl.CalibratedCells.B10_002

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_003 : Rect CalibratedAt ⟨(129/320),(259/640),.linear⟩ ⟨(1/1024),(2683/655360),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(129/320),(1033/2560),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(129/320),(1033/2560),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1033/2560),(517/1280),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1033/2560),(517/1280),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(129/320),(517/1280),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(517/1280),(207/512),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(517/1280),(207/512),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(207/512),(259/640),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(207/512),(259/640),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(517/1280),(259/640),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(129/320),(517/1280),.linear⟩) (R := ⟨(3323/1310720),(8689/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(129/320),(517/1280),.linear⟩) (R := ⟨(8689/2621440),(2683/655360),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(517/1280),(259/640),.linear⟩) (R := ⟨(3323/1310720),(8689/2621440),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(517/1280),(259/640),.linear⟩) (R := ⟨(8689/2621440),(2683/655360),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
