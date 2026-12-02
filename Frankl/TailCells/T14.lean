import Frankl.TailCells.T13
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_82 : Covers (ScalarTail) (1343479/2097152) (2719725/4194304) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (1343479/2097152) (43024095/67108864) (by decide +kernel))
   (checkTail_sound (43024095/67108864) (21528431/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21528431/33554432) (43089629/67108864) (by decide +kernel))
   (checkTail_sound (43089629/67108864) (10780599/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (10780599/16777216) (43155163/67108864) (by decide +kernel))
   (checkTail_sound (43155163/67108864) (21593965/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21593965/33554432) (43220697/67108864) (by decide +kernel))
   (checkTail_sound (43220697/67108864) (5406683/8388608) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (5406683/8388608) (43286231/67108864) (by decide +kernel))
   (checkTail_sound (43286231/67108864) (21659499/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21659499/33554432) (43351765/67108864) (by decide +kernel))
   (checkTail_sound (43351765/67108864) (10846133/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (10846133/16777216) (43417299/67108864) (by decide +kernel))
   (checkTail_sound (43417299/67108864) (21725033/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21725033/33554432) (43482833/67108864) (by decide +kernel))
   (checkTail_sound (43482833/67108864) (2719725/4194304) (by decide +kernel))))))

end Frankl.Numerics
