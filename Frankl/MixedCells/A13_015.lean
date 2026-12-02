import Frankl.MixedCells.A13_014

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_015 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(273/400),(139/200),.baseline⟩ ⟨(4509/6400),(457/640),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(273/400),(1097/1600),.baseline⟩) (R := ⟨(4509/6400),(18097/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(273/400),(1097/1600),.baseline⟩) (R := ⟨(18097/25600),(9079/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(1097/1600),(551/800),.baseline⟩) (R := ⟨(4509/6400),(18097/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1097/1600),(551/800),.baseline⟩) (R := ⟨(18097/25600),(9079/12800),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(273/400),(1097/1600),.baseline⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1097/1600),(551/800),.baseline⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(551/800),(1107/1600),.baseline⟩) (R := ⟨(4509/6400),(18097/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(551/800),(1107/1600),.baseline⟩) (R := ⟨(18097/25600),(9079/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(1107/1600),(139/200),.baseline⟩) (R := ⟨(4509/6400),(18097/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1107/1600),(139/200),.baseline⟩) (R := ⟨(18097/25600),(9079/12800),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(551/800),(1107/1600),.baseline⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1107/1600),(139/200),.baseline⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
