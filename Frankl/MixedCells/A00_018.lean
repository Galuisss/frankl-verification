import Frankl.MixedCells.A00_017

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_018 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(481/800),(967/1600),.circle⟩ ⟨(1/4096),(8507/1310720),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(481/800),(3853/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(481/800),(3853/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(3853/6400),(1929/3200),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(3853/6400),(1929/3200),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(481/800),(1929/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1929/3200),(3863/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1929/3200),(3863/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(3863/6400),(967/1600),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(3863/6400),(967/1600),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(1929/3200),(967/1600),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(481/800),(967/1600),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
