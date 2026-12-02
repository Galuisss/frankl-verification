import Frankl.MixedCells.A02_002

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA02_003 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(31/50),(67/100),.circle⟩ ⟨(1/2),(57/100),.circle⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(1/2),(207/400),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(207/400),(107/200),.circle⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(1/2),(107/200),.circle⟩) (by decide +kernel)))
    (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(107/200),(221/400),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(253/400),(129/200),.circle⟩) (R := ⟨(107/200),(221/400),.circle⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(221/400),(57/100),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(253/400),(129/200),.circle⟩) (R := ⟨(221/400),(57/100),.circle⟩) (by decide +kernel))))
    (rect_join_right (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(107/200),(221/400),.circle⟩) (by decide +kernel))
    (rect_join_left (mixed_centered_cell (S := ⟨(129/200),(263/400),.circle⟩) (R := ⟨(221/400),(57/100),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(263/400),(67/100),.circle⟩) (R := ⟨(221/400),(57/100),.circle⟩) (by decide +kernel))))))

end Frankl.Numerics
