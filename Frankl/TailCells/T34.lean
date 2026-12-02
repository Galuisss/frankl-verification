import Frankl.TailCells.T33
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover6_59 : Covers (ScalarTail) (1933285/2097152) (491513/524288) :=
  (cover_join (cover_join (cover_join (checkTail_sound (1933285/2097152) (15499047/16777216) (by decide +kernel))
   (checkTail_sound (15499047/16777216) (7765907/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (7765907/8388608) (15564581/16777216) (by decide +kernel))
   (checkTail_sound (15564581/16777216) (3899337/4194304) (by decide +kernel))))
   (cover_join (cover_join (cover_join (checkTail_sound (3899337/4194304) (31227463/33554432) (by decide +kernel))
   (checkTail_sound (31227463/33554432) (15630115/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (15630115/16777216) (31292997/33554432) (by decide +kernel))
   (checkTail_sound (31292997/33554432) (7831441/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (7831441/8388608) (31358531/33554432) (by decide +kernel))
   (checkTail_sound (31358531/33554432) (15695649/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (15695649/16777216) (31424065/33554432) (by decide +kernel))
   (checkTail_sound (31424065/33554432) (491513/524288) (by decide +kernel))))))

end Frankl.Numerics
