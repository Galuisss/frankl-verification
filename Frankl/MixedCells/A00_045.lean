import Frankl.MixedCells.A00_044

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_045 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(521/800),(263/400),.circle⟩ ⟨(1/4096),(8347/655360),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(521/800),(2089/3200),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(521/800),(2089/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2089/3200),(1047/1600),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2089/3200),(1047/1600),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(521/800),(1047/1600),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1047/1600),(2099/3200),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1047/1600),(2099/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2099/3200),(263/400),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2099/3200),(263/400),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(1047/1600),(263/400),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(521/800),(263/400),.circle⟩) (R := ⟨(8507/1310720),(8347/655360),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
