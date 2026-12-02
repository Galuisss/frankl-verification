import Frankl.MixedCells.A00_020

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_021 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(119/200),(243/400),.circle⟩ ⟨(8347/655360),(8267/327680),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(119/200),(243/400),.circle⟩) (R := ⟨(8347/655360),(8267/327680),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
