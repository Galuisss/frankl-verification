import Frankl.TailCells.T04
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover4_6 : Covers (ScalarTail) (98305/262144) (229377/524288) :=
  (cover_join (cover_join (cover_join (checkTail_sound (98305/262144) (1605647/4194304) (by decide +kernel))
   (checkTail_sound (1605647/4194304) (819207/2097152) (by decide +kernel)))
   (cover_join (checkTail_sound (819207/2097152) (1671181/4194304) (by decide +kernel))
   (checkTail_sound (1671181/4194304) (425987/1048576) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (425987/1048576) (1736715/4194304) (by decide +kernel))
   (checkTail_sound (1736715/4194304) (884741/2097152) (by decide +kernel)))
   (cover_join (checkTail_sound (884741/2097152) (1802249/4194304) (by decide +kernel))
   (checkTail_sound (1802249/4194304) (229377/524288) (by decide +kernel)))))

end Frankl.Numerics
