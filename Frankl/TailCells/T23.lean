import Frankl.TailCells.T22
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_88 : Covers (ScalarTail) (360445/524288) (2916327/4194304) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (360445/524288) (46169727/67108864) (by decide +kernel))
   (checkTail_sound (46169727/67108864) (23101247/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23101247/33554432) (46235261/67108864) (by decide +kernel))
   (checkTail_sound (46235261/67108864) (11567007/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11567007/16777216) (46300795/67108864) (by decide +kernel))
   (checkTail_sound (46300795/67108864) (23166781/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23166781/33554432) (46366329/67108864) (by decide +kernel))
   (checkTail_sound (46366329/67108864) (5799887/8388608) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (5799887/8388608) (46431863/67108864) (by decide +kernel))
   (checkTail_sound (46431863/67108864) (23232315/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23232315/33554432) (46497397/67108864) (by decide +kernel))
   (checkTail_sound (46497397/67108864) (11632541/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11632541/16777216) (46562931/67108864) (by decide +kernel))
   (checkTail_sound (46562931/67108864) (23297849/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23297849/33554432) (46628465/67108864) (by decide +kernel))
   (checkTail_sound (46628465/67108864) (2916327/4194304) (by decide +kernel))))))

end Frankl.Numerics
