import Frankl.TailCells.T25
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_91 : Covers (ScalarTail) (2981861/4194304) (753657/1048576) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (2981861/4194304) (47742543/67108864) (by decide +kernel))
   (checkTail_sound (47742543/67108864) (23887655/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23887655/33554432) (47808077/67108864) (by decide +kernel))
   (checkTail_sound (47808077/67108864) (11960211/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11960211/16777216) (47873611/67108864) (by decide +kernel))
   (checkTail_sound (47873611/67108864) (23953189/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23953189/33554432) (47939145/67108864) (by decide +kernel))
   (checkTail_sound (47939145/67108864) (5996489/8388608) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (5996489/8388608) (48004679/67108864) (by decide +kernel))
   (checkTail_sound (48004679/67108864) (24018723/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (24018723/33554432) (48070213/67108864) (by decide +kernel))
   (checkTail_sound (48070213/67108864) (12025745/16777216) (by decide +kernel))))
   (cover_join (checkTail_sound (12025745/16777216) (24084257/33554432) (by decide +kernel))
   (checkTail_sound (24084257/33554432) (753657/1048576) (by decide +kernel)))))

end Frankl.Numerics
