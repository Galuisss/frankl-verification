import Frankl.MixedCells.A10_004

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA10_005 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(273/400),(139/200),.baseline⟩ ⟨(8347/655360),(8267/327680),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(273/400),(139/200),.baseline⟩) (R := ⟨(8347/655360),(8267/327680),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
