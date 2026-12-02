import Frankl.MixedCells.A01_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA02_000 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(31/50),.circle⟩ ⟨(1/2),(107/200),.circle⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(233/400),.circle⟩) (R := ⟨(1/2),(207/400),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(233/400),(119/200),.circle⟩) (R := ⟨(1/2),(207/400),.circle⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(233/400),.circle⟩) (R := ⟨(207/400),(107/200),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(233/400),(119/200),.circle⟩) (R := ⟨(207/400),(107/200),.circle⟩) (by decide +kernel))))
    (rect_join_right (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(1/2),(207/400),.circle⟩) (by decide +kernel))
    (rect_join_left (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(207/400),(107/200),.circle⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(207/400),(107/200),.circle⟩) (by decide +kernel)))))

end Frankl.Numerics
