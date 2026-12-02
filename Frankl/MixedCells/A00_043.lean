import Frankl.MixedCells.A00_042

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_043 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(31/50),(129/200),.circle⟩ ⟨(8267/327680),(8227/163840),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(8267/327680),(8227/163840),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
