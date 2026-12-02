import Frankl.MixedCells.A13_012

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA13_013 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(1107/1600),(139/200),.baseline⟩ ⟨(17853/25600),(8957/12800),.baseline⟩ :=
  (rect_join_left (rect_join_right (rect_join_left (mixed_centered_cell (S := ⟨(1107/1600),(4433/6400),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4433/6400),(2219/3200),.baseline⟩) (R := ⟨(17853/25600),(35767/51200),.baseline⟩) (by decide +kernel)))
    (mixed_centered_cell (S := ⟨(1107/1600),(2219/3200),.baseline⟩) (R := ⟨(35767/51200),(8957/12800),.baseline⟩) (by decide +kernel)))
    (rect_join_right (rect_join_left (rect_join_right (mixed_centered_cell (S := ⟨(2219/3200),(4443/6400),.baseline⟩) (R := ⟨(17853/25600),(71473/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(2219/3200),(4443/6400),.baseline⟩) (R := ⟨(71473/102400),(35767/51200),.baseline⟩) (by decide +kernel)))
    (rect_join_right (mixed_centered_cell (S := ⟨(4443/6400),(139/200),.baseline⟩) (R := ⟨(17853/25600),(71473/102400),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4443/6400),(139/200),.baseline⟩) (R := ⟨(71473/102400),(35767/51200),.baseline⟩) (by decide +kernel))))
    (rect_join_left (mixed_centered_cell (S := ⟨(2219/3200),(4443/6400),.baseline⟩) (R := ⟨(35767/51200),(8957/12800),.baseline⟩) (by decide +kernel))
    (mixed_centered_cell (S := ⟨(4443/6400),(139/200),.baseline⟩) (R := ⟨(35767/51200),(8957/12800),.baseline⟩) (by decide +kernel)))))

end Frankl.Numerics
