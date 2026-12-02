import Frankl.MixedCells.A01_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA01_001 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(67/100),.circle⟩ ⟨(9/20),(1/2),.linear⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel)))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(19/40),(39/80),.linear⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(39/80),(1/2),.linear⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(19/40),(1/2),.linear⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(9/20),(19/40),.linear⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(19/40),(1/2),.linear⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(19/40),(1/2),.linear⟩) (by decide +kernel)))))

end Frankl.Numerics
