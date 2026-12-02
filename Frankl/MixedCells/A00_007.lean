import Frankl.MixedCells.A00_006

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_007 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(233/400),(937/1600),.circle⟩ ⟨(1/4096),(8507/1310720),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(233/400),(3733/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(233/400),(3733/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(3733/6400),(1869/3200),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(3733/6400),(1869/3200),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(233/400),(1869/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1869/3200),(3743/6400),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1869/3200),(3743/6400),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(3743/6400),(937/1600),.circle⟩) (R := ⟨(1/4096),(10747/10485760),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(3743/6400),(937/1600),.circle⟩) (R := ⟨(10747/10485760),(9467/5242880),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(1869/3200),(937/1600),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(233/400),(937/1600),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
