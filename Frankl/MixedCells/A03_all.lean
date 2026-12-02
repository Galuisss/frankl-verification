import Frankl.MixedCells.A03_010

namespace Frankl.Numerics

theorem checkedA03 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(57/100),(67/100),.circle⟩ ⟨(139/200),1,.baseline⟩ :=
  (rect_join_right (rect_join_right (rect_join_left (rect_join_right checkedA03_000
    checkedA03_001)
    (rect_join_right (rect_join_left checkedA03_002
    (rect_join_right (rect_join_left checkedA03_003
    checkedA03_004)
    checkedA03_005))
    (rect_join_left checkedA03_006
    checkedA03_007)))
    (rect_join_left checkedA03_008
    checkedA03_009))
    checkedA03_010)

end Frankl.Numerics
