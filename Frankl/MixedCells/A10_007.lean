import Frankl.MixedCells.A10_006

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA10_007 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(8227/163840),(8207/81920),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(8227/163840),(8207/81920),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
