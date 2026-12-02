import Frankl.TailCells.T23
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_89 : Covers (ScalarTail) (2916327/4194304) (1474547/2097152) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (2916327/4194304) (46693999/67108864) (by decide +kernel))
   (checkTail_sound (46693999/67108864) (23363383/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23363383/33554432) (46759533/67108864) (by decide +kernel))
   (checkTail_sound (46759533/67108864) (11698075/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11698075/16777216) (46825067/67108864) (by decide +kernel))
   (checkTail_sound (46825067/67108864) (23428917/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23428917/33554432) (46890601/67108864) (by decide +kernel))
   (checkTail_sound (46890601/67108864) (5865421/8388608) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (5865421/8388608) (46956135/67108864) (by decide +kernel))
   (checkTail_sound (46956135/67108864) (23494451/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23494451/33554432) (47021669/67108864) (by decide +kernel))
   (checkTail_sound (47021669/67108864) (11763609/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11763609/16777216) (47087203/67108864) (by decide +kernel))
   (checkTail_sound (47087203/67108864) (23559985/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23559985/33554432) (47152737/67108864) (by decide +kernel))
   (checkTail_sound (47152737/67108864) (1474547/2097152) (by decide +kernel))))))

end Frankl.Numerics
