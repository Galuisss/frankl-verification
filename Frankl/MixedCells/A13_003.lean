import Frankl.MixedCells.A13_002

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_003 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(273/400),.baseline⟩ ⟨(4509/6400),(457/640),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(67/100),(1077/1600),.baseline⟩) (R := ⟨(4509/6400),(9079/12800),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(1077/1600),(541/800),.baseline⟩) (R := ⟨(4509/6400),(18097/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1077/1600),(541/800),.baseline⟩) (R := ⟨(18097/25600),(9079/12800),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(67/100),(1077/1600),.baseline⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1077/1600),(541/800),.baseline⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(541/800),(1087/1600),.baseline⟩) (R := ⟨(4509/6400),(18097/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(541/800),(1087/1600),.baseline⟩) (R := ⟨(18097/25600),(9079/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(1087/1600),(273/400),.baseline⟩) (R := ⟨(4509/6400),(18097/25600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1087/1600),(273/400),.baseline⟩) (R := ⟨(18097/25600),(9079/12800),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(541/800),(1087/1600),.baseline⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(1087/1600),(273/400),.baseline⟩) (R := ⟨(9079/12800),(457/640),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
