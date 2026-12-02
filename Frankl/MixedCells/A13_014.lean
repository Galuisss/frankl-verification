import Frankl.MixedCells.A13_013

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_014 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(551/800),(139/200),.baseline⟩ ⟨(8957/12800),(4509/6400),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(551/800),(2209/3200),.baseline⟩) (R := ⟨(8957/12800),(719/1024),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2209/3200),(1107/1600),.baseline⟩) (R := ⟨(8957/12800),(719/1024),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(551/800),(2209/3200),.baseline⟩) (R := ⟨(719/1024),(4509/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2209/3200),(1107/1600),.baseline⟩) (R := ⟨(719/1024),(4509/6400),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1107/1600),(2219/3200),.baseline⟩) (R := ⟨(8957/12800),(35889/51200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1107/1600),(2219/3200),.baseline⟩) (R := ⟨(35889/51200),(719/1024),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2219/3200),(139/200),.baseline⟩) (R := ⟨(8957/12800),(35889/51200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2219/3200),(139/200),.baseline⟩) (R := ⟨(35889/51200),(719/1024),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(1107/1600),(2219/3200),.baseline⟩) (R := ⟨(719/1024),(4509/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2219/3200),(139/200),.baseline⟩) (R := ⟨(719/1024),(4509/6400),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
