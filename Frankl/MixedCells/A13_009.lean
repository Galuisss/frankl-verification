import Frankl.MixedCells.A13_008

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_009 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(551/800),(1107/1600),.baseline⟩ ⟨(17853/25600),(8957/12800),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(551/800),(4413/6400),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4413/6400),(2209/3200),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(551/800),(2209/3200),.baseline⟩) (R := ⟨(35767/51200),(8957/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2209/3200),(1107/1600),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2209/3200),(1107/1600),.baseline⟩) (R := ⟨(35767/51200),(8957/12800),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
