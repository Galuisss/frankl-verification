import Frankl.MomentCells.Part10

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_10_144 : MomentRange 144 10 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4608) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4609) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4610) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4611) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4612) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4613) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4614) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4615) (k := 15) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4616) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4617) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4618) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4619) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4620) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4621) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4622) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4623) (k := 15) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4624) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4625) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4626) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4627) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4628) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4629) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4630) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4631) (k := 15) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4632) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4633) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4634) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4635) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4636) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4637) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4638) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4639) (k := 15) (by decide +kernel)))))))

end Frankl.Numerics
