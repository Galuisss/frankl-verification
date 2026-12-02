import Frankl.CalibratedCells.B10_021

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_022 : Rect CalibratedAt ⟨(67/160),(269/640),.linear⟩ ⟨(1/1024),(2683/655360),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(67/160),(1073/2560),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(67/160),(1073/2560),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(1073/2560),(537/1280),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(1073/2560),(537/1280),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(67/160),(537/1280),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(537/1280),(215/512),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(537/1280),(215/512),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(215/512),(269/640),.linear⟩) (R := ⟨(1/1024),(7163/5242880),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(215/512),(269/640),.linear⟩) (R := ⟨(7163/5242880),(4603/2621440),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(537/1280),(269/640),.linear⟩) (R := ⟨(4603/2621440),(3323/1310720),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(67/160),(269/640),.linear⟩) (R := ⟨(3323/1310720),(2683/655360),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
