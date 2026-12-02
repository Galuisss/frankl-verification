import Frankl.MomentCells.Part20

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_10_154 : MomentRange 154 10 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4928) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4929) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4930) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4931) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4932) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4933) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4934) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4935) (k := 15) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4936) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4937) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4938) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4939) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4940) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4941) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4942) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4943) (k := 15) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4944) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4945) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4946) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4947) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4948) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4949) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4950) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4951) (k := 15) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 2476) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2477) (k := 14) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 2478) (k := 14) (by decide +kernel))
  (moment_range_leaf (j := 2479) (k := 14) (by decide +kernel))))))

end Frankl.Numerics
