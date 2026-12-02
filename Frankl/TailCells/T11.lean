import Frankl.TailCells.T10
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover6_39 : Covers (ScalarTail) (1277945/2097152) (163839/262144) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (1277945/2097152) (20479887/33554432) (by decide +kernel))
   (checkTail_sound (20479887/33554432) (10256327/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (10256327/16777216) (20545421/33554432) (by decide +kernel))
   (checkTail_sound (20545421/33554432) (5144547/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (5144547/8388608) (20610955/33554432) (by decide +kernel))
   (checkTail_sound (20610955/33554432) (10321861/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (10321861/16777216) (20676489/33554432) (by decide +kernel))
   (checkTail_sound (20676489/33554432) (2588657/4194304) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (2588657/4194304) (20742023/33554432) (by decide +kernel))
   (checkTail_sound (20742023/33554432) (10387395/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (10387395/16777216) (20807557/33554432) (by decide +kernel))
   (checkTail_sound (20807557/33554432) (5210081/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (5210081/8388608) (20873091/33554432) (by decide +kernel))
   (checkTail_sound (20873091/33554432) (10452929/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (10452929/16777216) (20938625/33554432) (by decide +kernel))
   (checkTail_sound (20938625/33554432) (163839/262144) (by decide +kernel))))))

end Frankl.Numerics
