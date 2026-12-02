import Frankl.MixedCells.A12_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_000 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(541/800),.baseline⟩ ⟨(139/200),(4509/6400),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(1077/1600),.baseline⟩) (R := ⟨(139/200),(17853/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(1077/1600),.baseline⟩) (R := ⟨(17853/25600),(8957/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(1077/1600),(541/800),.baseline⟩) (R := ⟨(139/200),(17853/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1077/1600),(541/800),.baseline⟩) (R := ⟨(17853/25600),(8957/12800),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(1077/1600),.baseline⟩) (R := ⟨(8957/12800),(719/1024),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(1077/1600),.baseline⟩) (R := ⟨(719/1024),(4509/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(1077/1600),(541/800),.baseline⟩) (R := ⟨(8957/12800),(719/1024),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1077/1600),(541/800),.baseline⟩) (R := ⟨(719/1024),(4509/6400),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
