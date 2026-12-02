import Frankl.MixedCells.A13_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_001 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(541/800),(273/400),.baseline⟩ ⟨(139/200),(8957/12800),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(541/800),(2169/3200),.baseline⟩) (R := ⟨(139/200),(17853/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2169/3200),(1087/1600),.baseline⟩) (R := ⟨(139/200),(17853/25600),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(541/800),(1087/1600),.baseline⟩) (R := ⟨(17853/25600),(8957/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(1087/1600),(2179/3200),.baseline⟩) (R := ⟨(139/200),(17853/25600),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(2179/3200),(273/400),.baseline⟩) (R := ⟨(139/200),(7129/10240),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2179/3200),(273/400),.baseline⟩) (R := ⟨(7129/10240),(17853/25600),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(1087/1600),(2179/3200),.baseline⟩) (R := ⟨(17853/25600),(8957/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2179/3200),(273/400),.baseline⟩) (R := ⟨(17853/25600),(8957/12800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
