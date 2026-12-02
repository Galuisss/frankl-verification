import Frankl.MixedCells.A13_005

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_006 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(1097/1600),(551/800),.baseline⟩ ⟨(17853/25600),(8957/12800),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(1097/1600),(4393/6400),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4393/6400),(2199/3200),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(1097/1600),(2199/3200),.baseline⟩) (R := ⟨(35767/51200),(8957/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(2199/3200),(4403/6400),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4403/6400),(551/800),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(2199/3200),(551/800),.baseline⟩) (R := ⟨(35767/51200),(8957/12800),.baseline⟩) (by decide +kernel))))

end Frankl.Numerics
