import Frankl.MixedCells.A00_045

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_046 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(129/200),(263/400),.circle⟩ ⟨(8347/655360),(8267/327680),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(129/200),(263/400),.circle⟩) (R := ⟨(8347/655360),(8267/327680),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
