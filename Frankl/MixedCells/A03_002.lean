import Frankl.MixedCells.A03_001

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_002 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(31/50),(129/200),.circle⟩ ⟨(139/200),(1173/1600),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(139/200),(4509/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(4509/6400),(457/640),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(253/400),(511/800),.circle⟩) (R := ⟨(139/200),(4509/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(511/800),(129/200),.circle⟩) (R := ⟨(139/200),(4509/6400),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(253/400),(511/800),.circle⟩) (R := ⟨(4509/6400),(457/640),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(511/800),(129/200),.circle⟩) (R := ⟨(4509/6400),(457/640),.baseline⟩) (by decide +kernel)))))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(457/640),(4631/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(4631/6400),(1173/1600),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(253/400),(511/800),.circle⟩) (R := ⟨(457/640),(4631/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(511/800),(129/200),.circle⟩) (R := ⟨(457/640),(4631/6400),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(253/400),(129/200),.circle⟩) (R := ⟨(4631/6400),(1173/1600),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
