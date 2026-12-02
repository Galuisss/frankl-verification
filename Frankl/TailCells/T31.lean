import Frankl.TailCells.T30
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover4_13 : Covers (ScalarTail) (425979/524288) (229373/262144) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (425979/524288) (6848431/8388608) (by decide +kernel))
   (checkTail_sound (6848431/8388608) (3440599/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (3440599/4194304) (6913965/8388608) (by decide +kernel))
   (checkTail_sound (6913965/8388608) (1736683/2097152) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (1736683/2097152) (6979499/8388608) (by decide +kernel))
   (checkTail_sound (6979499/8388608) (3506133/4194304) (by decide +kernel)))
   (checkTail_sound (3506133/4194304) (884725/1048576) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (884725/1048576) (3571667/4194304) (by decide +kernel))
   (checkTail_sound (3571667/4194304) (1802217/2097152) (by decide +kernel)))
   (cover_join (checkTail_sound (1802217/2097152) (3637201/4194304) (by decide +kernel))
   (checkTail_sound (3637201/4194304) (229373/262144) (by decide +kernel)))))

end Frankl.Numerics
