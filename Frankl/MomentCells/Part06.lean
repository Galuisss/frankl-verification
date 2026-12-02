import Frankl.MomentCells.Part05

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem moment_8_33 : MomentRange 33 8 :=
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 528) (k := 12) (by decide +kernel))
  (moment_range_join (moment_range_leaf (j := 1058) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1059) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1060) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1061) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1062) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1063) (k := 13) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1064) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1065) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1066) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1067) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1068) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1069) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1070) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1071) (k := 13) (by decide +kernel))))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1072) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1073) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1074) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1075) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1076) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1077) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1078) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1079) (k := 13) (by decide +kernel)))))
  (moment_range_join (moment_range_join (moment_range_join (moment_range_leaf (j := 1080) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1081) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1082) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1083) (k := 13) (by decide +kernel))))
  (moment_range_join (moment_range_join (moment_range_leaf (j := 1084) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1085) (k := 13) (by decide +kernel)))
  (moment_range_join (moment_range_leaf (j := 1086) (k := 13) (by decide +kernel))
  (moment_range_leaf (j := 1087) (k := 13) (by decide +kernel)))))))

end Frankl.Numerics
