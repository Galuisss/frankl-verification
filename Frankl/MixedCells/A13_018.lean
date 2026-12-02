import Frankl.MixedCells.A13_017

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_018 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(1173/1600),(617/800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(67/100),(541/800),.baseline⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(541/800),(273/400),.baseline⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(67/100),(273/400),.baseline⟩) (R := ⟨(4753/6400),(2407/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(273/400),(551/800),.baseline⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(551/800),(139/200),.baseline⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(273/400),(139/200),.baseline⟩) (R := ⟨(4753/6400),(2407/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(273/400),.baseline⟩) (R := ⟨(2407/3200),(195/256),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(273/400),.baseline⟩) (R := ⟨(195/256),(617/800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(273/400),(139/200),.baseline⟩) (R := ⟨(2407/3200),(195/256),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(273/400),(139/200),.baseline⟩) (R := ⟨(195/256),(617/800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
