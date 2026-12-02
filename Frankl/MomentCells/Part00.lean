import Frankl.MomentEnvelope

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_4_0 : MomentRange 0 4 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 0) (k := 7) (by decide +kernel))
  (moment_range_leaf (j := 1) (k := 7) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2) (k := 7) (by decide +kernel))
  (moment_range_leaf (j := 3) (k := 7) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4) (k := 7) (by decide +kernel))
  (moment_range_join (moment_range_leaf (j := 10) (k := 8) (by decide +kernel))
  (moment_range_leaf (j := 11) (k := 8) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 12) (k := 8) (by decide +kernel))
  (moment_range_leaf (j := 13) (k := 8) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 14) (k := 8) (by decide +kernel))
  (moment_range_leaf (j := 15) (k := 8) (by decide +kernel))))))

end Frankl.Numerics
