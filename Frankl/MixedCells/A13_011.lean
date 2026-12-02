import Frankl.MixedCells.A13_010

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_011 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(2219/3200),(139/200),.baseline⟩ ⟨(139/200),(7129/10240),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(2219/3200),(8881/12800),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(8881/12800),(4443/6400),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(2219/3200),(8881/12800),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(8881/12800),(4443/6400),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(4443/6400),(8891/12800),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(8891/12800),(139/200),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(4443/6400),(8891/12800),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(8891/12800),(139/200),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
