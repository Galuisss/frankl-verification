import Frankl.MixedCells.A03_003

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_004 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(263/400),(67/100),.circle⟩ ⟨(139/200),(457/640),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(263/400),(531/800),.circle⟩) (R := ⟨(139/200),(8957/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(263/400),(531/800),.circle⟩) (R := ⟨(8957/12800),(4509/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(531/800),(1067/1600),.circle⟩) (R := ⟨(139/200),(8957/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1067/1600),(67/100),.circle⟩) (R := ⟨(139/200),(8957/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(531/800),(1067/1600),.circle⟩) (R := ⟨(8957/12800),(4509/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1067/1600),(67/100),.circle⟩) (R := ⟨(8957/12800),(4509/6400),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(263/400),(531/800),.circle⟩) (R := ⟨(4509/6400),(9079/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(263/400),(531/800),.circle⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(531/800),(1067/1600),.circle⟩) (R := ⟨(4509/6400),(9079/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1067/1600),(67/100),.circle⟩) (R := ⟨(4509/6400),(9079/12800),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(531/800),(67/100),.circle⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
