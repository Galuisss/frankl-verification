import Frankl.MomentCells.Part11

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_10_145 : MomentRange 145 10 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4640) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4641) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4642) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4643) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4644) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4645) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4646) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4647) (k := 15) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4648) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4649) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4650) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4651) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4652) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4653) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4654) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4655) (k := 15) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4656) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4657) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4658) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4659) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4660) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4661) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4662) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4663) (k := 15) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 4664) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4665) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4666) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4667) (k := 15) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 4668) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4669) (k := 15) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 4670) (k := 15) (by decide +kernel))
  (moment_range_leaf (j := 4671) (k := 15) (by decide +kernel)))))))

end Frankl.Numerics
