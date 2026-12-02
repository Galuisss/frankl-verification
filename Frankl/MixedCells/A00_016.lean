import Frankl.MixedCells.A00_015

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_016 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(957/1600),(481/800),.circle⟩ ⟨(1/4096),(8507/1310720),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(957/1600),(3833/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(957/1600),(3833/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(3833/6400),(1919/3200),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(3833/6400),(1919/3200),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(957/1600),(1919/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1919/3200),(3843/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1919/3200),(3843/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(3843/6400),(481/800),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(3843/6400),(481/800),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(1919/3200),(481/800),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(957/1600),(481/800),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
