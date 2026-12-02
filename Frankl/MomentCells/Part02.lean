import Frankl.MomentCells.Part01

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_6_6 : MomentRange 6 6 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 96) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 97) (k := 10) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 98) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 99) (k := 10) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 100) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 101) (k := 10) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 102) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 103) (k := 10) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 104) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 105) (k := 10) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 106) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 107) (k := 10) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 108) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 109) (k := 10) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 110) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 111) (k := 10) (by decide +kernel))))))

end Frankl.Numerics
