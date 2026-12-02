import Frankl.TailCells.T08
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover5_18 : Covers (ScalarTail) (294911/524288) (622589/1048576) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (294911/524288) (9469919/16777216) (by decide +kernel))
   (checkTail_sound (9469919/16777216) (4751343/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (4751343/8388608) (9535453/16777216) (by decide +kernel))
   (checkTail_sound (9535453/16777216) (2392055/4194304) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (2392055/4194304) (9600987/16777216) (by decide +kernel))
   (checkTail_sound (9600987/16777216) (4816877/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (4816877/8388608) (9666521/16777216) (by decide +kernel))
   (checkTail_sound (9666521/16777216) (1212411/2097152) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (1212411/2097152) (9732055/16777216) (by decide +kernel))
   (checkTail_sound (9732055/16777216) (4882411/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (4882411/8388608) (9797589/16777216) (by decide +kernel))
   (checkTail_sound (9797589/16777216) (2457589/4194304) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (2457589/4194304) (9863123/16777216) (by decide +kernel))
   (checkTail_sound (9863123/16777216) (4947945/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (4947945/8388608) (9928657/16777216) (by decide +kernel))
   (checkTail_sound (9928657/16777216) (622589/1048576) (by decide +kernel))))))

end Frankl.Numerics
