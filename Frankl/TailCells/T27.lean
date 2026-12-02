import Frankl.TailCells.T26
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover6_46 : Covers (ScalarTail) (753657/1048576) (1540081/2097152) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (753657/1048576) (24149791/33554432) (by decide +kernel))
   (checkTail_sound (24149791/33554432) (12091279/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (12091279/16777216) (24215325/33554432) (by decide +kernel))
   (checkTail_sound (24215325/33554432) (6062023/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (6062023/8388608) (24280859/33554432) (by decide +kernel))
   (checkTail_sound (24280859/33554432) (12156813/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (12156813/16777216) (24346393/33554432) (by decide +kernel))
   (checkTail_sound (24346393/33554432) (3047395/4194304) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (3047395/4194304) (24411927/33554432) (by decide +kernel))
   (checkTail_sound (24411927/33554432) (12222347/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (12222347/16777216) (24477461/33554432) (by decide +kernel))
   (checkTail_sound (24477461/33554432) (6127557/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (6127557/8388608) (24542995/33554432) (by decide +kernel))
   (checkTail_sound (24542995/33554432) (12287881/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (12287881/16777216) (24608529/33554432) (by decide +kernel))
   (checkTail_sound (24608529/33554432) (1540081/2097152) (by decide +kernel))))))

end Frankl.Numerics
