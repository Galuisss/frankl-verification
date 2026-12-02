import Frankl.TailCells.T05
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover4_7 : Covers (ScalarTail) (229377/524288) (1/2) :=
  (cover_join (cover_join (cover_join (checkTail_sound (229377/524288) (1867783/4194304) (by decide +kernel))
   (cover_join (checkTail_sound (1867783/4194304) (3768333/8388608) (by decide +kernel))
   (checkTail_sound (3768333/8388608) (950275/2097152) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (950275/2097152) (3833867/8388608) (by decide +kernel))
   (checkTail_sound (3833867/8388608) (1933317/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (1933317/4194304) (3899401/8388608) (by decide +kernel))
   (checkTail_sound (3899401/8388608) (491521/1048576) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (491521/1048576) (3964935/8388608) (by decide +kernel))
   (checkTail_sound (3964935/8388608) (1998851/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (1998851/4194304) (4030469/8388608) (by decide +kernel))
   (checkTail_sound (4030469/8388608) (1015809/2097152) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (1015809/2097152) (4096003/8388608) (by decide +kernel))
   (checkTail_sound (4096003/8388608) (2064385/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (2064385/4194304) (4161537/8388608) (by decide +kernel))
   (checkTail_sound (4161537/8388608) (1/2) (by decide +kernel))))))

end Frankl.Numerics
