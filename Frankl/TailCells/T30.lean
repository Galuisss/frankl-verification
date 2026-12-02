import Frankl.TailCells.T29
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover5_25 : Covers (ScalarTail) (819191/1048576) (425979/524288) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (819191/1048576) (13139823/16777216) (by decide +kernel))
   (checkTail_sound (13139823/16777216) (6586295/8388608) (by decide +kernel)))
   (checkTail_sound (6586295/8388608) (3309531/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (3309531/4194304) (6651829/8388608) (by decide +kernel))
   (checkTail_sound (6651829/8388608) (1671149/2097152) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (1671149/2097152) (6717363/8388608) (by decide +kernel))
   (checkTail_sound (6717363/8388608) (3375065/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (3375065/4194304) (6782897/8388608) (by decide +kernel))
   (checkTail_sound (6782897/8388608) (425979/524288) (by decide +kernel)))))

end Frankl.Numerics
