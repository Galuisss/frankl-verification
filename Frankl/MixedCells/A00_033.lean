import Frankl.MixedCells.A00_032

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedA00_033 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(31/50),(501/800),.circle⟩ ⟨(8507/1310720),(8347/655360),.baseline⟩ :=
  (mixed_centered_cell (S := ⟨(31/50),(501/800),.circle⟩) (R := ⟨(8507/1310720),(8347/655360),.baseline⟩) (by decide +kernel))

end Frankl.Numerics
