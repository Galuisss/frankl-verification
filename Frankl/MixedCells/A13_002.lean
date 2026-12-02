import Frankl.MixedCells.A13_001

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_002 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(541/800),(273/400),.baseline⟩ ⟨(8957/12800),(4509/6400),.baseline⟩ :=
  (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(541/800),(1087/1600),.baseline⟩) (R := ⟨(8957/12800),(719/1024),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(541/800),(1087/1600),.baseline⟩) (R := ⟨(719/1024),(4509/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(1087/1600),(2179/3200),.baseline⟩) (R := ⟨(8957/12800),(719/1024),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2179/3200),(273/400),.baseline⟩) (R := ⟨(8957/12800),(719/1024),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(1087/1600),(2179/3200),.baseline⟩) (R := ⟨(719/1024),(4509/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2179/3200),(273/400),.baseline⟩) (R := ⟨(719/1024),(4509/6400),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
