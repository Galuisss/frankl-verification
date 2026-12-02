import Frankl.MixedCells.A02_all

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA03_000 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(31/50),.circle⟩ ⟨(139/200),(1173/1600),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(233/400),.circle⟩) (R := ⟨(139/200),(457/640),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(233/400),(119/200),.circle⟩) (R := ⟨(139/200),(457/640),.baseline⟩) (by decide +kernel)))
    (rect_join_left (mixed_centered_cell (S := ⟨(57/100),(233/400),.circle⟩) (R := ⟨(457/640),(1173/1600),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(233/400),(119/200),.circle⟩) (R := ⟨(457/640),(1173/1600),.baseline⟩) (by decide +kernel))))
    (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(139/200),(457/640),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(139/200),(4509/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(4509/6400),(457/640),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(457/640),(1173/1600),.baseline⟩) (by decide +kernel))
    (rect_join_right (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(457/640),(4631/6400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(243/400),(31/50),.circle⟩) (R := ⟨(4631/6400),(1173/1600),.baseline⟩) (by decide +kernel))))))

end Frankl.Numerics
