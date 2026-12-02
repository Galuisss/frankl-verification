import Frankl.MixedCells.A13_004

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_005 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(1097/1600),(551/800),.baseline⟩ ⟨(139/200),(17853/25600),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(1097/1600),(4393/6400),.baseline⟩) (R := ⟨(139/200),(7129/10240),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4393/6400),(2199/3200),.baseline⟩) (R := ⟨(139/200),(7129/10240),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(1097/1600),(4393/6400),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4393/6400),(2199/3200),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(2199/3200),(4403/6400),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2199/3200),(4403/6400),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(4403/6400),(551/800),.baseline⟩) (R := ⟨(139/200),(71229/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4403/6400),(551/800),.baseline⟩) (R := ⟨(71229/102400),(7129/10240),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(2199/3200),(4403/6400),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4403/6400),(551/800),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
