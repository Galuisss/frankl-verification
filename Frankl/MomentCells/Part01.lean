import Frankl.MomentCells.Part00

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_5_2 : MomentRange 2 5 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 16) (k := 8) (by decide +kernel))
  (moment_range_leaf (j := 17) (k := 8) (by decide +kernel)))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 36) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 37) (k := 9) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 38) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 39) (k := 9) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 40) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 41) (k := 9) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 42) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 43) (k := 9) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 44) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 45) (k := 9) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 46) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 47) (k := 9) (by decide +kernel))))))

end Frankl.Numerics
