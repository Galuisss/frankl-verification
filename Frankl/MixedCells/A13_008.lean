import Frankl.MixedCells.A13_007

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_008 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(551/800),(1107/1600),.baseline⟩ ⟨(139/200),(17853/25600),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(551/800),(4413/6400),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(551/800),(4413/6400),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(4413/6400),(2209/3200),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4413/6400),(2209/3200),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(551/800),(4413/6400),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4413/6400),(2209/3200),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(2209/3200),(4423/6400),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2209/3200),(4423/6400),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(4423/6400),(1107/1600),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4423/6400),(1107/1600),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(2209/3200),(4423/6400),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4423/6400),(1107/1600),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
