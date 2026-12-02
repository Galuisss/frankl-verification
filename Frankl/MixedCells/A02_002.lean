import Frankl.MixedCells.A02_001

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA02_002 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(119/200),(31/50),.circle⟩ ⟨(107/200),(57/100),.circle⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(107/200),(87/160),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(87/160),(221/400),.circle⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(107/200),(221/400),.circle⟩) (by decide +kernel)))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(221/400),(449/800),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(449/800),(57/100),.circle⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(221/400),(449/800),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(449/800),(57/100),.circle⟩) (by decide +kernel)))))

end Frankl.Numerics
