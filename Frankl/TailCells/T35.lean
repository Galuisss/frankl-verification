import Frankl.TailCells.T34
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_120 : Covers (ScalarTail) (491513/524288) (3964871/4194304) :=
  (cover_join (cover_join (cover_join (checkTail_sound (491513/524288) (31489599/33554432) (by decide +kernel))
   (checkTail_sound (31489599/33554432) (15761183/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (15761183/16777216) (31555133/33554432) (by decide +kernel))
   (checkTail_sound (31555133/33554432) (7896975/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (7896975/8388608) (31620667/33554432) (by decide +kernel))
   (checkTail_sound (31620667/33554432) (15826717/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (15826717/16777216) (31686201/33554432) (by decide +kernel))
   (checkTail_sound (31686201/33554432) (3964871/4194304) (by decide +kernel)))))

end Frankl.Numerics
