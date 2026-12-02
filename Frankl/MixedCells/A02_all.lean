import Frankl.MixedCells.A02_003

namespace Frankl.Numerics

theorem checkedA02 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(67/100),.circle⟩ ⟨(1/2),(57/100),.circle⟩ :=
  (rect_join_left (rect_join_right checkedA02_000
    (rect_join_left checkedA02_001
    checkedA02_002))
    checkedA02_003)

end Frankl.Numerics
