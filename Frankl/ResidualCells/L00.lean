import Frankl.ResidualCheck
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem LCover4_0 : Covers (fun x => 0 ≤ residualNumerator x) (1/65536) (1114487/26214400) :=
  (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (checkW_sound (1/65536) (2752487/107374182400) (by decide +kernel))
   (checkW_sound (2752487/107374182400) (1933287/53687091200) (by decide +kernel)))
   (checkW_sound (1933287/53687091200) (1523687/26843545600) (by decide +kernel)))
   (checkW_sound (1523687/26843545600) (1318887/13421772800) (by decide +kernel)))
   (checkW_sound (1318887/13421772800) (1216487/6710886400) (by decide +kernel)))
   (checkW_sound (1216487/6710886400) (1165287/3355443200) (by decide +kernel)))
   (checkW_sound (1165287/3355443200) (1139687/1677721600) (by decide +kernel)))
   (checkW_sound (1139687/1677721600) (1126887/838860800) (by decide +kernel)))
   (checkW_sound (1126887/838860800) (1120487/419430400) (by decide +kernel)))
   (cover_join (checkW_sound (1120487/419430400) (3355061/838860800) (by decide +kernel))
   (checkW_sound (3355061/838860800) (1117287/209715200) (by decide +kernel))))
   (cover_join (checkW_sound (1117287/209715200) (3348661/419430400) (by decide +kernel))
   (checkW_sound (3348661/419430400) (1115687/104857600) (by decide +kernel))))
   (cover_join (checkW_sound (1115687/104857600) (3345461/209715200) (by decide +kernel))
   (checkW_sound (3345461/209715200) (1114887/52428800) (by decide +kernel))))
   (cover_join (checkW_sound (1114887/52428800) (3343861/104857600) (by decide +kernel))
   (checkW_sound (3343861/104857600) (1114487/26214400) (by decide +kernel))))

end Frankl.Numerics
