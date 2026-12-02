import Frankl.MomentCells.Part06

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_9_68 : MomentRange 68 9 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1088) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1089) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1090) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1091) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1092) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1093) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1094) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1095) (k := 13) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1096) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1097) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1098) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1099) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1100) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1101) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1102) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1103) (k := 13) (by decide +kernel))))))

end Frankl.Numerics
