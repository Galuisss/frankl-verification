import Frankl.MixedCells.A00_052

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_053 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(67/100),.circle⟩ ⟨(8197/40960),(2/5),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(57/100),(31/50),.circle⟩) (R := ⟨(8197/40960),(8195/32768),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(57/100),(31/50),.circle⟩) (R := ⟨(8195/32768),(24581/81920),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(67/100),.circle⟩) (R := ⟨(8197/40960),(8195/32768),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(31/50),(67/100),.circle⟩) (R := ⟨(8195/32768),(24581/81920),.baseline⟩) (by decide +kernel))))
    (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(24581/81920),(57349/163840),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(24581/81920),(57349/163840),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(57349/163840),(2/5),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(119/200),(31/50),.circle⟩) (R := ⟨(57349/163840),(2/5),.baseline⟩) (by decide +kernel))))
    (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(67/100),.circle⟩) (R := ⟨(24581/81920),(57349/163840),.baseline⟩) (by decide +kernel))
    (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(129/200),.circle⟩) (R := ⟨(57349/163840),(2/5),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(129/200),(67/100),.circle⟩) (R := ⟨(57349/163840),(2/5),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
