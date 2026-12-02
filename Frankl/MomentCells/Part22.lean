import Frankl.MomentCells.Part21

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_10_155 : MomentRange 155 10 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 2480) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2481) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2482) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2483) (k := 14) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 2484) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2485) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2486) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2487) (k := 14) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 2488) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2489) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2490) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2491) (k := 14) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 2492) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2493) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2494) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2495) (k := 14) (by decide +kernel))))))

end Frankl.Numerics
