import Frankl.MomentCells.Part28

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_4_3 : MomentRange 3 4 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 192) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 193) (k := 10) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 194) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 195) (k := 10) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 196) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 197) (k := 10) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 198) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 199) (k := 10) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 100) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 101) (k := 9) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 102) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 103) (k := 9) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 104) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 105) (k := 9) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 106) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 107) (k := 9) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 108) (k := 9) (by decide +kernel))
  (moment_range_leaf (j := 109) (k := 9) (by decide +kernel)))
  (moment_range_leaf (j := 55) (k := 8) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 56) (k := 8) (by decide +kernel))
  (moment_range_leaf (j := 57) (k := 8) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 58) (k := 8) (by decide +kernel))
  (moment_range_leaf (j := 59) (k := 8) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 60) (k := 8) (by decide +kernel))
  (moment_range_leaf (j := 61) (k := 8) (by decide +kernel)))
  (moment_range_leaf (j := 31) (k := 7) (by decide +kernel)))))

end Frankl.Numerics
