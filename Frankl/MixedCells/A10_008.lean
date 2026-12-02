import Frankl.MixedCells.A10_007

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA10_008 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(8207/81920),(8197/40960),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(8207/81920),(8197/40960),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
