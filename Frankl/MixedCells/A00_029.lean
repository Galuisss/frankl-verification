import Frankl.MixedCells.A00_028

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_029 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(119/200),(31/50),.circle⟩ ⟨(8267/327680),(8227/163840),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(8267/327680),(8227/163840),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
