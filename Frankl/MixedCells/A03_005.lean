import Frankl.MixedCells.A03_004

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_005 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(129/200),(67/100),.circle⟩ ⟨(457/640),(1173/1600),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(129/200),(521/800),.circle⟩) (R := ⟨(457/640),(4631/6400),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(521/800),(263/400),.circle⟩) (R := ⟨(457/640),(9201/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(521/800),(263/400),.circle⟩) (R := ⟨(9201/12800),(4631/6400),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(129/200),(521/800),.circle⟩) (R := ⟨(4631/6400),(1173/1600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(521/800),(263/400),.circle⟩) (R := ⟨(4631/6400),(1173/1600),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(263/400),(531/800),.circle⟩) (R := ⟨(457/640),(9201/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(263/400),(531/800),.circle⟩) (R := ⟨(9201/12800),(4631/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(531/800),(67/100),.circle⟩) (R := ⟨(457/640),(9201/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(531/800),(67/100),.circle⟩) (R := ⟨(9201/12800),(4631/6400),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(263/400),(531/800),.circle⟩) (R := ⟨(4631/6400),(1173/1600),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(531/800),(67/100),.circle⟩) (R := ⟨(4631/6400),(9323/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(531/800),(67/100),.circle⟩) (R := ⟨(9323/12800),(1173/1600),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
