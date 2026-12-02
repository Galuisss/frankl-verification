import Frankl.MixedCells.A10_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA11_000 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(2/5),(1/2),.linear⟩ :=
  (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(2/5),(9/20),.linear⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(9/20),(1/2),.linear⟩) (by decide +kernel)))

end Frankl.Numerics
