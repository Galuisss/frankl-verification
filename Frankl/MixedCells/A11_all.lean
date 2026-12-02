import Frankl.MixedCells.A11_000

namespace Frankl.Numerics

theorem checkedA11 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(2/5),(1/2),.linear⟩ :=
  checkedA11_000

end Frankl.Numerics
