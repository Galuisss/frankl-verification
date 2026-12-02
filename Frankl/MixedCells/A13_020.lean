import Frankl.MixedCells.A13_019

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_020 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(339/400),1,.baseline⟩ :=
  (rect_join_right (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(339/400),(1417/1600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(1417/1600),(739/800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(739/800),(1539/1600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(1539/1600),1,.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
