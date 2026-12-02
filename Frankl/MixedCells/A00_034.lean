import Frankl.MixedCells.A00_033

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_034 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(501/800),(1007/1600),.circle⟩ ⟨(1/4096),(8507/1310720),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(501/800),(4013/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(501/800),(4013/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(4013/6400),(2009/3200),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4013/6400),(2009/3200),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(501/800),(2009/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(2009/3200),(4023/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2009/3200),(4023/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(4023/6400),(1007/1600),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4023/6400),(1007/1600),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(2009/3200),(1007/1600),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(501/800),(1007/1600),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
