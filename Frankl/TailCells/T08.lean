import Frankl.TailCells.T07
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover5_17 : Covers (ScalarTail) (557055/1048576) (294911/524288) :=
  (cover_join (cover_join (cover_join (checkTail_sound (557055/1048576) (4489207/8388608) (by decide +kernel))
   (checkTail_sound (4489207/8388608) (2260987/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (2260987/4194304) (4554741/8388608) (by decide +kernel))
   (cover_join (checkTail_sound (4554741/8388608) (9142249/16777216) (by decide +kernel))
   (checkTail_sound (9142249/16777216) (1146877/2097152) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (1146877/2097152) (9207783/16777216) (by decide +kernel))
   (checkTail_sound (9207783/16777216) (4620275/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (4620275/8388608) (9273317/16777216) (by decide +kernel))
   (checkTail_sound (9273317/16777216) (2326521/4194304) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (2326521/4194304) (9338851/16777216) (by decide +kernel))
   (checkTail_sound (9338851/16777216) (4685809/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (4685809/8388608) (9404385/16777216) (by decide +kernel))
   (checkTail_sound (9404385/16777216) (294911/524288) (by decide +kernel))))))

end Frankl.Numerics
