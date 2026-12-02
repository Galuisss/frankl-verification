import Frankl.TailCells.T14
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_83 : Covers (ScalarTail) (2719725/4194304) (688123/1048576) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (2719725/4194304) (43548367/67108864) (by decide +kernel))
   (checkTail_sound (43548367/67108864) (21790567/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21790567/33554432) (43613901/67108864) (by decide +kernel))
   (checkTail_sound (43613901/67108864) (10911667/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (10911667/16777216) (43679435/67108864) (by decide +kernel))
   (checkTail_sound (43679435/67108864) (21856101/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21856101/33554432) (43744969/67108864) (by decide +kernel))
   (checkTail_sound (43744969/67108864) (5472217/8388608) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (5472217/8388608) (43810503/67108864) (by decide +kernel))
   (checkTail_sound (43810503/67108864) (21921635/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21921635/33554432) (43876037/67108864) (by decide +kernel))
   (checkTail_sound (43876037/67108864) (10977201/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (10977201/16777216) (43941571/67108864) (by decide +kernel))
   (checkTail_sound (43941571/67108864) (21987169/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21987169/33554432) (44007105/67108864) (by decide +kernel))
   (checkTail_sound (44007105/67108864) (688123/1048576) (by decide +kernel))))))

end Frankl.Numerics
