import Frankl.MixedCells.A00_049

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_050 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(129/200),(67/100),.circle⟩ ⟨(8267/327680),(8227/163840),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(8267/327680),(8227/163840),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
