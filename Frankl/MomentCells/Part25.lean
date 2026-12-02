import Frankl.MomentCells.Part24

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_8_40 : MomentRange 40 8 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1280) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1281) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1282) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1283) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1284) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1285) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1286) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1287) (k := 13) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1288) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1289) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1290) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1291) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1292) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1293) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1294) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1295) (k := 13) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1296) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1297) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1298) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1299) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1300) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1301) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1302) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1303) (k := 13) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1304) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1305) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1306) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1307) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1308) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1309) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1310) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1311) (k := 13) (by decide +kernel)))))))

end Frankl.Numerics
