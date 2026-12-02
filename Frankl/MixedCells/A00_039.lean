import Frankl.MixedCells.A00_038

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_039 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(1017/1600),(511/800),.circle⟩ ⟨(1/4096),(8507/1310720),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(1017/1600),(4073/6400),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4073/6400),(2039/3200),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(1017/1600),(2039/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2039/3200),(511/800),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2039/3200),(511/800),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(1017/1600),(511/800),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
