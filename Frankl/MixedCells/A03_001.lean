import Frankl.MixedCells.A03_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_001 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(31/50),.circle⟩ ⟨(1173/1600),(617/800),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(233/400),.circle⟩) (R := ⟨(1173/1600),(2407/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(233/400),(119/200),.circle⟩) (R := ⟨(1173/1600),(2407/3200),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(57/100),(119/200),.circle⟩) (R := ⟨(2407/3200),(617/800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(1173/1600),(2407/3200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(1173/1600),(2407/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(2407/3200),(617/800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(2407/3200),(617/800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
