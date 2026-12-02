import Frankl.MixedCells.A02_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA02_001 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(119/200),.circle⟩ ⟨(107/200),(57/100),.circle⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(57/100),(233/400),.circle⟩) (R := ⟨(107/200),(87/160),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(57/100),(233/400),.circle⟩) (R := ⟨(87/160),(221/400),.circle⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(233/400),(119/200),.circle⟩) (R := ⟨(107/200),(87/160),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(233/400),(119/200),.circle⟩) (R := ⟨(87/160),(221/400),.circle⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(57/100),(233/400),.circle⟩) (R := ⟨(221/400),(449/800),.circle⟩) (by decide +kernel))
    (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(461/800),.circle⟩) (R := ⟨(449/800),(57/100),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(461/800),(233/400),.circle⟩) (R := ⟨(449/800),(57/100),.circle⟩) (by decide +kernel))))
    (rect_join_right (mixed_centered_cell (S := ⟨(233/400),(119/200),.circle⟩) (R := ⟨(221/400),(449/800),.circle⟩) (by decide +kernel))
    (rect_join_left (mixed_centered_cell (S := ⟨(233/400),(471/800),.circle⟩) (R := ⟨(449/800),(57/100),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(471/800),(119/200),.circle⟩) (R := ⟨(449/800),(57/100),.circle⟩) (by decide +kernel))))))

end Frankl.Numerics
