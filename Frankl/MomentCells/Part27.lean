import Frankl.MomentCells.Part26

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_7_21 : MomentRange 21 7 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 672) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 673) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 674) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 675) (k := 12) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 676) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 677) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 678) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 679) (k := 12) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 680) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 681) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 682) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 683) (k := 12) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 684) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 685) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 686) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 687) (k := 12) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 688) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 689) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 690) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 691) (k := 12) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 692) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 693) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 694) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 695) (k := 12) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 348) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 349) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 350) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 351) (k := 11) (by decide +kernel))))))

end Frankl.Numerics
