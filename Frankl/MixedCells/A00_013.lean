import Frankl.MixedCells.A00_012

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_013 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(233/400),(119/200),.circle⟩ ⟨(8347/655360),(8267/327680),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(233/400),(119/200),.circle⟩) (R := ⟨(8347/655360),(8267/327680),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
