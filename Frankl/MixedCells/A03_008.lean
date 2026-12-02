import Frankl.MixedCells.A03_007

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_008 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(31/50),.circle⟩ ⟨(617/800),(339/400),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(617/800),(2529/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(2529/3200),(259/320),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(617/800),(2529/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(2529/3200),(259/320),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(259/320),(339/400),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(259/320),(2651/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(2651/3200),(339/400),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
