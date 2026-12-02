import Frankl.TailCells.T02
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover3_1 : Covers (ScalarTail) (32771/262144) (32769/131072) :=
  (cover_join (cover_join (cover_join (checkTail_sound (32771/262144) (294935/2097152) (by decide +kernel))
   (checkTail_sound (294935/2097152) (163851/1048576) (by decide +kernel)))
   (cover_join (checkTail_sound (163851/1048576) (360469/2097152) (by decide +kernel))
   (checkTail_sound (360469/2097152) (98309/524288) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (98309/524288) (426003/2097152) (by decide +kernel))
   (checkTail_sound (426003/2097152) (229385/1048576) (by decide +kernel)))
   (cover_join (checkTail_sound (229385/1048576) (491537/2097152) (by decide +kernel))
   (checkTail_sound (491537/2097152) (32769/131072) (by decide +kernel)))))

end Frankl.Numerics
