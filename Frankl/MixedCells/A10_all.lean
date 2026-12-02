import Frankl.MixedCells.A10_009

namespace Frankl.Numerics

theorem checkedA10 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(1/4096),(2/5),.baseline⟩ :=
  (rect_join_right (rect_join_right (rect_join_right (rect_join_right (rect_join_left (rect_join_right (rect_join_left checkedA10_000
    checkedA10_001)
    checkedA10_002)
    (rect_join_right (rect_join_left checkedA10_003
    checkedA10_004)
    checkedA10_005))
    checkedA10_006)
    checkedA10_007)
    checkedA10_008)
    checkedA10_009)

end Frankl.Numerics
