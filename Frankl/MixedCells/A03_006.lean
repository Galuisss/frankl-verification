import Frankl.MixedCells.A03_005

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_006 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(31/50),(129/200),.circle⟩ ⟨(1173/1600),(617/800),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(4753/6400),(2407/3200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(253/400),(129/200),.circle⟩) (R := ⟨(1173/1600),(4753/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(253/400),(129/200),.circle⟩) (R := ⟨(4753/6400),(2407/3200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(31/50),(253/400),.circle⟩) (R := ⟨(2407/3200),(617/800),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(253/400),(129/200),.circle⟩) (R := ⟨(2407/3200),(195/256),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(253/400),(129/200),.circle⟩) (R := ⟨(195/256),(617/800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
