import Frankl.MomentCells.Part07

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_9_69 : MomentRange 69 9 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1104) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1105) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1106) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1107) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1108) (k := 13) (by decide +kernel))
  (moment_range_join (moment_range_leaf (j := 2218) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2219) (k := 14) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 2220) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2221) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2222) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2223) (k := 14) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 2224) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2225) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2226) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2227) (k := 14) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 2228) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2229) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2230) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2231) (k := 14) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 2232) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2233) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2234) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2235) (k := 14) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 2236) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2237) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2238) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2239) (k := 14) (by decide +kernel)))))))

end Frankl.Numerics
