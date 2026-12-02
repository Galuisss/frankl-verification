import Frankl.MixedCells.A01_001

namespace Frankl.Numerics

theorem checkedA01 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(67/100),.circle⟩ ⟨(2/5),(1/2),.linear⟩ :=
  (rect_join_right checkedA01_000
    checkedA01_001)

end Frankl.Numerics
