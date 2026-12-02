import Frankl.MixedCells.A03_009

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_010 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(67/100),.circle⟩ ⟨(339/400),1,.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(339/400),(1417/1600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(339/400),(1417/1600),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(57/100),(31/50),.circle⟩) (R := ⟨(1417/1600),(739/800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(339/400),(1417/1600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(339/400),(1417/1600),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(31/50),(67/100),.circle⟩) (R := ⟨(1417/1600),(739/800),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(57/100),(31/50),.circle⟩) (R := ⟨(739/800),(1539/1600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(57/100),(31/50),.circle⟩) (R := ⟨(1539/1600),1,.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(67/100),.circle⟩) (R := ⟨(739/800),(1539/1600),.baseline⟩) (by decide +kernel))
    (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(1539/1600),1,.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(1539/1600),1,.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
