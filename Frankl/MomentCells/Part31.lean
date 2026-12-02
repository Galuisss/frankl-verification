import Frankl.MomentCells.Part30

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_1_1 : MomentRange 1 1 :=
  (moment_range_join (moment_range_leaf (j := 2) (k := 2) (by decide +kernel))
  (moment_range_join (moment_range_leaf (j := 6) (k := 3) (by decide +kernel))
  (moment_range_join (moment_range_leaf (j := 14) (k := 4) (by decide +kernel))
  (moment_range_join (moment_range_leaf (j := 30) (k := 5) (by decide +kernel))
  (moment_range_join (moment_range_leaf (j := 62) (k := 6) (by decide +kernel))
  (moment_range_join (moment_range_leaf (j := 126) (k := 7) (by decide +kernel))
  (moment_range_leaf (j := 127) (k := 7) (by decide +kernel))))))))

end Frankl.Numerics
