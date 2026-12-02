import Frankl.MixedCells.A13_003

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_004 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(273/400),(1097/1600),.baseline⟩ ⟨(139/200),(8957/12800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(273/400),(2189/3200),.baseline⟩) (R := ⟨(139/200),(7129/10240),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(273/400),(2189/3200),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(2189/3200),(4383/6400),.baseline⟩) (R := ⟨(139/200),(7129/10240),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4383/6400),(1097/1600),.baseline⟩) (R := ⟨(139/200),(7129/10240),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(2189/3200),(1097/1600),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(273/400),(2189/3200),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(273/400),(2189/3200),.baseline⟩) (R := ⟨(35767/51200),(8957/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2189/3200),(1097/1600),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2189/3200),(1097/1600),.baseline⟩) (R := ⟨(35767/51200),(8957/12800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
