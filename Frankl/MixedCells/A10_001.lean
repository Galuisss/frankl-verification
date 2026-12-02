import Frankl.MixedCells.A10_000

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA10_001 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(541/800),(273/400),.baseline⟩ ⟨(1/4096),(8347/655360),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(541/800),(2169/3200),.baseline⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(541/800),(2169/3200),.baseline⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2169/3200),(1087/1600),.baseline⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2169/3200),(1087/1600),.baseline⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(541/800),(1087/1600),.baseline⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1087/1600),(2179/3200),.baseline⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1087/1600),(2179/3200),.baseline⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2179/3200),(273/400),.baseline⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2179/3200),(273/400),.baseline⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(1087/1600),(273/400),.baseline⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(541/800),(273/400),.baseline⟩) (R := ⟨(8507/1310720),(8347/655360),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
