import Frankl.ResidualCells.L03
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem LCover1_1 : Covers (fun x => 0 ≤ residualNumerator x) (1114137/3276800) (17/25) :=
  (cover_join (cover_join (checkW_sound (1114137/3276800) (1114127/2621440) (by decide +kernel))
   (cover_join (checkW_sound (1114127/2621440) (12255357/26214400) (by decide +kernel))
   (checkW_sound (12255357/26214400) (3342361/6553600) (by decide +kernel))))
   (cover_join (cover_join (checkW_sound (3342361/6553600) (14483531/26214400) (by decide +kernel))
   (cover_join (checkW_sound (14483531/26214400) (30081149/52428800) (by decide +kernel))
   (checkW_sound (30081149/52428800) (7798809/13107200) (by decide +kernel))))
   (cover_join (cover_join (checkW_sound (7798809/13107200) (32309323/52428800) (by decide +kernel))
   (cover_join (checkW_sound (32309323/52428800) (65732733/104857600) (by decide +kernel))
   (checkW_sound (65732733/104857600) (3342341/5242880) (by decide +kernel))))
   (cover_join (cover_join (checkW_sound (3342341/5242880) (67960907/104857600) (by decide +kernel))
   (checkW_sound (67960907/104857600) (34537497/52428800) (by decide +kernel)))
   (cover_join (cover_join (checkW_sound (34537497/52428800) (5570563/8388608) (by decide +kernel))
   (checkW_sound (5570563/8388608) (70189081/104857600) (by decide +kernel)))
   (cover_join (checkW_sound (70189081/104857600) (141492249/209715200) (by decide +kernel))
   (cover_join (checkW_sound (141492249/209715200) (56819717/83886080) (by decide +kernel))
   (checkW_sound (56819717/83886080) (17/25) (by decide +kernel)))))))))

end Frankl.Numerics
