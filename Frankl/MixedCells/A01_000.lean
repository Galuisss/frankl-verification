import Frankl.MixedCells.A00_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA01_000 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(67/100),.circle⟩ ⟨(2/5),(9/20),.linear⟩ :=
  (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(57/100),(31/50),.circle⟩) (R := ⟨(2/5),(17/40),.linear⟩) (by decide +kernel))
    (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel))))
    (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(67/100),.circle⟩) (R := ⟨(2/5),(17/40),.linear⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(31/50),(67/100),.circle⟩) (R := ⟨(17/40),(9/20),.linear⟩) (by decide +kernel))))

end Frankl.Numerics
