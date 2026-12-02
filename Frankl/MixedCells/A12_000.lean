import Frankl.MixedCells.A11_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA12_000 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(1/2),(57/100),.circle⟩ :=
  (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(1/2),(107/200),.circle⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(107/200),(221/400),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(139/200),.baseline⟩) (R := ⟨(221/400),(57/100),.circle⟩) (by decide +kernel))))

end Frankl.Numerics
