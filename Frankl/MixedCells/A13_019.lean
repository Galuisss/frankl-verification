import Frankl.MixedCells.A13_018

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_019 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(617/800),(339/400),.baseline⟩ :=
  (rect_join_right (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(67/100),(273/400),.baseline⟩) (R := ⟨(617/800),(2529/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(273/400),(139/200),.baseline⟩) (R := ⟨(617/800),(2529/3200),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(2529/3200),(259/320),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(259/320),(2651/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(2651/3200),(339/400),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
