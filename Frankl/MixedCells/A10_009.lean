import Frankl.MixedCells.A10_008

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA10_009 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(8197/40960),(2/5),.baseline⟩ :=
  (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(8197/40960),(24581/81920),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(24581/81920),(2/5),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
