import Frankl.MixedCells.A03_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA10_000 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(541/800),.baseline⟩ ⟨(1/4096),(8347/655360),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(67/100),(2149/3200),.baseline⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(67/100),(2149/3200),.baseline⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2149/3200),(1077/1600),.baseline⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2149/3200),(1077/1600),.baseline⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(67/100),(1077/1600),.baseline⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1077/1600),(2159/3200),.baseline⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1077/1600),(2159/3200),.baseline⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2159/3200),(541/800),.baseline⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2159/3200),(541/800),.baseline⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(1077/1600),(541/800),.baseline⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(67/100),(541/800),.baseline⟩) (R := ⟨(8507/1310720),(8347/655360),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
