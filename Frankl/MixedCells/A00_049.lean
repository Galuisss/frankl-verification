import Frankl.MixedCells.A00_048

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_049 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(263/400),(67/100),.circle⟩ ⟨(8347/655360),(8267/327680),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(263/400),(67/100),.circle⟩) (R := ⟨(8347/655360),(8267/327680),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
