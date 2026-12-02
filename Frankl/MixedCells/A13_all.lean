import Frankl.MixedCells.A13_020

namespace Frankl.Numerics

theorem checkedA13 : Rect (fun x y => x ∈ arcBand → y ∉ arcBand → ArcAt x y) ⟨(67/100),(139/200),.baseline⟩ ⟨(139/200),1,.baseline⟩ :=
  (rect_join_right (rect_join_right (rect_join_right (rect_join_right (rect_join_left (rect_join_right (rect_join_left checkedA13_000
    (rect_join_right checkedA13_001
    checkedA13_002))
    checkedA13_003)
    (rect_join_right (rect_join_left (rect_join_right (rect_join_left checkedA13_004
    (rect_join_right checkedA13_005
    checkedA13_006))
    checkedA13_007)
    (rect_join_right (rect_join_left (rect_join_right checkedA13_008
    checkedA13_009)
    (rect_join_right (rect_join_left checkedA13_010
    (rect_join_right checkedA13_011
    checkedA13_012))
    checkedA13_013))
    checkedA13_014))
    checkedA13_015))
    (rect_join_left checkedA13_016
    checkedA13_017))
    checkedA13_018)
    checkedA13_019)
    checkedA13_020)

end Frankl.Numerics
