import Frankl.MomentCells.Part29

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_2_1 : MomentRange 1 2 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 32) (k := 7) (by decide +kernel))
  (moment_range_leaf (j := 33) (k := 7) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 34) (k := 7) (by decide +kernel))
  (moment_range_leaf (j := 35) (k := 7) (by decide +kernel))))
  (moment_range_join (moment_range_leaf (j := 18) (k := 6) (by decide +kernel))
  (moment_range_leaf (j := 19) (k := 6) (by decide +kernel))))
  (moment_range_join (moment_range_leaf (j := 10) (k := 5) (by decide +kernel))
  (moment_range_leaf (j := 11) (k := 5) (by decide +kernel))))
  (moment_range_leaf (j := 3) (k := 3) (by decide +kernel)))

end Frankl.Numerics
