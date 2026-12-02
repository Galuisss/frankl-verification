import Frankl.MixedCells.A03_008

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_009 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(31/50),(67/100),.circle⟩ ⟨(617/800),(339/400),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(617/800),(2529/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(253/400),(129/200),.circle⟩) (R := ⟨(617/800),(2529/3200),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(2529/3200),(259/320),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(129/200),(263/400),.circle⟩) (R := ⟨(617/800),(2529/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(263/400),(67/100),.circle⟩) (R := ⟨(617/800),(2529/3200),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(2529/3200),(259/320),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(259/320),(2651/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(2651/3200),(339/400),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(259/320),(2651/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(2651/3200),(339/400),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
