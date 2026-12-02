import Frankl.MomentCells.Part16

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_10_150 : MomentRange 150 10 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4800) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4801) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4802) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4803) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4804) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4805) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4806) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4807) (k := 15) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4808) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4809) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4810) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4811) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4812) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4813) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4814) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4815) (k := 15) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4816) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4817) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4818) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4819) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4820) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4821) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4822) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4823) (k := 15) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4824) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4825) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4826) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4827) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4828) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4829) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4830) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4831) (k := 15) (by decide +kernel)))))))

end Frankl.Numerics
