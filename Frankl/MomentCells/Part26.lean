import Frankl.MomentCells.Part25

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_8_41 : MomentRange 41 8 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1312) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1313) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1314) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1315) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1316) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1317) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1318) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1319) (k := 13) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1320) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1321) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1322) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1323) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1324) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1325) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1326) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1327) (k := 13) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1328) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1329) (k := 13) (by decide +kernel)))
  (moment_range_leaf (j := 665) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 666) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 667) (k := 12) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 668) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 669) (k := 12) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 670) (k := 12) (by decide +kernel))
  (moment_range_leaf (j := 671) (k := 12) (by decide +kernel))))))

end Frankl.Numerics
