import Frankl.MomentCells.Part04

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_8_32 : MomentRange 32 8 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 512) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 513) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 514) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 515) (k := 12) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 516) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 517) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 518) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 519) (k := 12) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 520) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 521) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 522) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 523) (k := 12) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 524) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 525) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 526) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 527) (k := 12) (by decide +kernel))))))

end Frankl.Numerics
