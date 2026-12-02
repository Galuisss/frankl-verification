import Frankl.MixedCells.A00_050

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_051 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(31/50),(67/100),.circle⟩ ⟨(8227/163840),(8207/81920),.baseline⟩ :=
  (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(8227/163840),(8207/81920),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(8227/163840),(8207/81920),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
