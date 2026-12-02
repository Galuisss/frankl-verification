import Frankl.MixedCells.A03_006

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_007 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(129/200),(67/100),.circle⟩ ⟨(1173/1600),(617/800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(129/200),(521/800),.circle⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(521/800),(263/400),.circle⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(129/200),(263/400),.circle⟩) (R := ⟨(4753/6400),(2407/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(263/400),(531/800),.circle⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(531/800),(67/100),.circle⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(263/400),(67/100),.circle⟩) (R := ⟨(4753/6400),(2407/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(129/200),(263/400),.circle⟩) (R := ⟨(2407/3200),(195/256),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(129/200),(263/400),.circle⟩) (R := ⟨(195/256),(617/800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(263/400),(67/100),.circle⟩) (R := ⟨(2407/3200),(195/256),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(263/400),(67/100),.circle⟩) (R := ⟨(195/256),(617/800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
