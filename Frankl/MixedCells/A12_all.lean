import Frankl.MixedCells.A12_000

namespace Frankl.Numerics

theorem checkedA12 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(1/2),(57/100),.circle⟩ :=
  checkedA12_000

end Frankl.Numerics
