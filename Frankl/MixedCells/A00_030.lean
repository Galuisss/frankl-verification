import Frankl.MixedCells.A00_029

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_030 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(31/50),.circle⟩ ⟨(8227/163840),(8207/81920),.baseline⟩ :=
  (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(8227/163840),(8207/81920),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(8227/163840),(8207/81920),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
