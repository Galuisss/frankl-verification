import Frankl.MixedCells.A13_009

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_010 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(1107/1600),(2219/3200),.baseline⟩ ⟨(139/200),(17853/25600),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1107/1600),(4433/6400),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1107/1600),(4433/6400),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(4433/6400),(8871/12800),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(8871/12800),(2219/3200),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(4433/6400),(8871/12800),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(8871/12800),(2219/3200),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (mixed_centered_cell (S := ⟨(1107/1600),(4433/6400),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(4433/6400),(2219/3200),.baseline⟩) (R := ⟨(7129/10240),(71351/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4433/6400),(2219/3200),.baseline⟩) (R := ⟨(71351/102400),(17853/25600),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
