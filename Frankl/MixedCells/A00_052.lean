import Frankl.MixedCells.A00_051

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_052 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(67/100),.circle⟩ ⟨(8207/81920),(8197/40960),.baseline⟩ :=
  (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(57/100),(31/50),.circle⟩) (R := ⟨(8207/81920),(24601/163840),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(57/100),(31/50),.circle⟩) (R := ⟨(24601/163840),(8197/40960),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(67/100),.circle⟩) (R := ⟨(8207/81920),(24601/163840),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(31/50),(67/100),.circle⟩) (R := ⟨(24601/163840),(8197/40960),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
