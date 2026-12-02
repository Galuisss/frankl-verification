import Frankl.MomentCells.Part27

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_6_11 : MomentRange 11 6 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 352) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 353) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 354) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 355) (k := 11) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 356) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 357) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 358) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 359) (k := 11) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 360) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 361) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 362) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 363) (k := 11) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 364) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 365) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 366) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 367) (k := 11) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 368) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 369) (k := 11) (by decide +kernel)))
  (moment_range_leaf (j := 185) (k := 10) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 186) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 187) (k := 10) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 188) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 189) (k := 10) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 190) (k := 10) (by decide +kernel))
  (moment_range_leaf (j := 191) (k := 10) (by decide +kernel))))))

end Frankl.Numerics
