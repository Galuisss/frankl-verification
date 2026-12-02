import Frankl.CalibratedCells.B10_013

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedB10_014 : Rect CalibratedAt ⟨(2/5),(33/80),.linear⟩ ⟨(2203/163840),(2123/81920),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(2/5),(129/320),.linear⟩) (R := ⟨(2203/163840),(2171/131072),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(2/5),(129/320),.linear⟩) (R := ⟨(2171/131072),(6449/327680),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(129/320),(13/32),.linear⟩) (R := ⟨(2203/163840),(2171/131072),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(129/320),(13/32),.linear⟩) (R := ⟨(2171/131072),(6449/327680),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(2/5),(13/32),.linear⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (calibrated_cell (S := ⟨(13/32),(131/320),.linear⟩) (R := ⟨(2203/163840),(2171/131072),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(13/32),(131/320),.linear⟩) (R := ⟨(2171/131072),(6449/327680),.baseline⟩) (by decide +kernel)))
    (rect_join_right (calibrated_cell (S := ⟨(131/320),(33/80),.linear⟩) (R := ⟨(2203/163840),(2171/131072),.baseline⟩) (by decide +kernel))
    (calibrated_cell (S := ⟨(131/320),(33/80),.linear⟩) (R := ⟨(2171/131072),(6449/327680),.baseline⟩) (by decide +kernel))))
    (calibrated_cell (S := ⟨(13/32),(33/80),.linear⟩) (R := ⟨(6449/327680),(2123/81920),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
