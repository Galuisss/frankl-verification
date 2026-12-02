import Frankl.TailCells.T11
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_80 : Covers (ScalarTail) (163839/262144) (2654191/4194304) :=
  (cover_join (cover_join (cover_join (checkTail_sound (163839/262144) (21004159/33554432) (by decide +kernel))
   (checkTail_sound (21004159/33554432) (10518463/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (10518463/16777216) (21069693/33554432) (by decide +kernel))
   (checkTail_sound (21069693/33554432) (5275615/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (5275615/8388608) (21135227/33554432) (by decide +kernel))
   (cover_join (checkTail_sound (21135227/33554432) (42303221/67108864) (by decide +kernel))
   (checkTail_sound (42303221/67108864) (10583997/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (10583997/16777216) (42368755/67108864) (by decide +kernel))
   (checkTail_sound (42368755/67108864) (21200761/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (21200761/33554432) (42434289/67108864) (by decide +kernel))
   (checkTail_sound (42434289/67108864) (2654191/4194304) (by decide +kernel))))))

end Frankl.Numerics
