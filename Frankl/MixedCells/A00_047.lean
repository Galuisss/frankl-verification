import Frankl.MixedCells.A00_046

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_047 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(263/400),(531/800),.circle⟩ ⟨(1/4096),(8347/655360),.baseline⟩ :=
  (rect_join_right (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(263/400),(2109/3200),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(263/400),(2109/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2109/3200),(1057/1600),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2109/3200),(1057/1600),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(263/400),(1057/1600),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(1057/1600),(2119/3200),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1057/1600),(2119/3200),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(2119/3200),(531/800),.circle⟩) (R := ⟨(1/4096),(9467/5242880),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2119/3200),(531/800),.circle⟩) (R := ⟨(9467/5242880),(8827/2621440),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(1057/1600),(531/800),.circle⟩) (R := ⟨(8827/2621440),(8507/1310720),.baseline⟩) (by decide +kernel))))
    (mixed_centered_cell (S := ⟨(263/400),(531/800),.circle⟩) (R := ⟨(8507/1310720),(8347/655360),.baseline⟩) (by decide +kernel)))

end Frankl.Numerics
