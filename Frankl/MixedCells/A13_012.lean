import Frankl.MixedCells.A13_011

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_012 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(2219/3200),(139/200),.baseline⟩ ⟨(7129/10240),(17853/25600),.baseline⟩ :=
  (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(2219/3200),(4443/6400),.baseline⟩) (R := ⟨(7129/10240),(71351/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2219/3200),(4443/6400),.baseline⟩) (R := ⟨(71351/102400),(17853/25600),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(4443/6400),(8891/12800),.baseline⟩) (R := ⟨(7129/10240),(71351/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(8891/12800),(139/200),.baseline⟩) (R := ⟨(7129/10240),(71351/102400),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(4443/6400),(139/200),.baseline⟩) (R := ⟨(71351/102400),(17853/25600),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
