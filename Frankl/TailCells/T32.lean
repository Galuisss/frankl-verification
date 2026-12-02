import Frankl.TailCells.T31
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover5_28 : Covers (ScalarTail) (229373/262144) (950259/1048576) :=
  (cover_join (cover_join (checkTail_sound (229373/262144) (3702735/4194304) (by decide +kernel))
   (cover_join (checkTail_sound (3702735/4194304) (7438237/8388608) (by decide +kernel))
   (checkTail_sound (7438237/8388608) (1867751/2097152) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (1867751/2097152) (7503771/8388608) (by decide +kernel))
   (checkTail_sound (7503771/8388608) (3768269/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (3768269/4194304) (7569305/8388608) (by decide +kernel))
   (checkTail_sound (7569305/8388608) (950259/1048576) (by decide +kernel)))))

end Frankl.Numerics
