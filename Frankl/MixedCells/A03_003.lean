import Frankl.MixedCells.A03_002

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_003 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(129/200),(263/400),.circle⟩ ⟨(139/200),(457/640),.baseline⟩ :=
  (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(129/200),(521/800),.circle⟩) (R := ⟨(139/200),(4509/6400),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(521/800),(263/400),.circle⟩) (R := ⟨(139/200),(8957/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(521/800),(263/400),.circle⟩) (R := ⟨(8957/12800),(4509/6400),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(129/200),(521/800),.circle⟩) (R := ⟨(4509/6400),(457/640),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(521/800),(263/400),.circle⟩) (R := ⟨(4509/6400),(9079/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(521/800),(263/400),.circle⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
