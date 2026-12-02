import Frankl.MomentCells.Part02

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_7_14 : MomentRange 14 7 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 224) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 225) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 226) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 227) (k := 11) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 228) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 229) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 230) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 231) (k := 11) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 232) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 233) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 234) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 235) (k := 11) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 236) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 237) (k := 11) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 238) (k := 11) (by decide +kernel))
  (moment_range_leaf (j := 239) (k := 11) (by decide +kernel))))))

end Frankl.Numerics
