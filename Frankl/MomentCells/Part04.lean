import Frankl.MomentCells.Part03

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_7_15 : MomentRange 15 7 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 240) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 241) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 242) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 243) (k := 11) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 244) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 245) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 246) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 247) (k := 11) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 496) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 497) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 498) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 499) (k := 12) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 500) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 501) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 502) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 503) (k := 12) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 504) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 505) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 506) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 507) (k := 12) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 508) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 509) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 510) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 511) (k := 12) (by decide +kernel)))))))

end Frankl.Numerics
