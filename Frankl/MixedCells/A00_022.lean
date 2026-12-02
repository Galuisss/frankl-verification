import Frankl.MixedCells.A00_021

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_022 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(243/400),(977/1600),.circle⟩ ⟨(1/4096),(8507/1310720),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(243/400),(3893/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(243/400),(3893/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(3893/6400),(1949/3200),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(3893/6400),(1949/3200),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(243/400),(1949/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1949/3200),(3903/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1949/3200),(3903/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(3903/6400),(977/1600),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(3903/6400),(977/1600),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(1949/3200),(977/1600),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(243/400),(977/1600),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
