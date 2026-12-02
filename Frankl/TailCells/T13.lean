import Frankl.TailCells.T12
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_81 : Covers (ScalarTail) (2654191/4194304) (1343479/2097152) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (2654191/4194304) (42499823/67108864) (by decide +kernel))
   (checkTail_sound (42499823/67108864) (21266295/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21266295/33554432) (42565357/67108864) (by decide +kernel))
   (checkTail_sound (42565357/67108864) (10649531/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (10649531/16777216) (42630891/67108864) (by decide +kernel))
   (checkTail_sound (42630891/67108864) (21331829/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21331829/33554432) (42696425/67108864) (by decide +kernel))
   (checkTail_sound (42696425/67108864) (5341149/8388608) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (5341149/8388608) (42761959/67108864) (by decide +kernel))
   (checkTail_sound (42761959/67108864) (21397363/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21397363/33554432) (42827493/67108864) (by decide +kernel))
   (checkTail_sound (42827493/67108864) (10715065/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (10715065/16777216) (42893027/67108864) (by decide +kernel))
   (checkTail_sound (42893027/67108864) (21462897/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21462897/33554432) (42958561/67108864) (by decide +kernel))
   (checkTail_sound (42958561/67108864) (1343479/2097152) (by decide +kernel))))))

end Frankl.Numerics
