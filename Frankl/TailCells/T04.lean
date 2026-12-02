import Frankl.TailCells.T03
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover3_2 : Covers (ScalarTail) (32769/131072) (98305/262144) :=
  (cover_join (cover_join (cover_join (checkTail_sound (32769/131072) (557071/2097152) (by decide +kernel))
   (checkTail_sound (557071/2097152) (294919/1048576) (by decide +kernel)))
   (cover_join (checkTail_sound (294919/1048576) (622605/2097152) (by decide +kernel))
   (cover_join (checkTail_sound (622605/2097152) (1277977/4194304) (by decide +kernel))
   (checkTail_sound (1277977/4194304) (163843/524288) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (163843/524288) (1343511/4194304) (by decide +kernel))
   (checkTail_sound (1343511/4194304) (688139/2097152) (by decide +kernel)))
   (cover_join (checkTail_sound (688139/2097152) (1409045/4194304) (by decide +kernel))
   (checkTail_sound (1409045/4194304) (360453/1048576) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (360453/1048576) (1474579/4194304) (by decide +kernel))
   (checkTail_sound (1474579/4194304) (753673/2097152) (by decide +kernel)))
   (cover_join (checkTail_sound (753673/2097152) (1540113/4194304) (by decide +kernel))
   (checkTail_sound (1540113/4194304) (98305/262144) (by decide +kernel))))))

end Frankl.Numerics
