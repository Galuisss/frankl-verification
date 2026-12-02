import Frankl.TailCells.T16
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_170 : Covers (ScalarTail) (2785259/4194304) (5603285/8388608) :=
  (cover_join (cover_join (cover_join (checkTail_sound (2785259/4194304) (44596911/67108864) (by decide +kernel))
   (checkTail_sound (44596911/67108864) (22314839/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (22314839/33554432) (44662445/67108864) (by decide +kernel))
   (checkTail_sound (44662445/67108864) (11173803/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11173803/16777216) (44727979/67108864) (by decide +kernel))
   (checkTail_sound (44727979/67108864) (22380373/33554432) (by decide +kernel)))
   (cover_join (cover_join (checkTail_sound (22380373/33554432) (89554259/134217728) (by decide +kernel))
   (checkTail_sound (89554259/134217728) (44793513/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (44793513/67108864) (89619793/134217728) (by decide +kernel))
   (checkTail_sound (89619793/134217728) (5603285/8388608) (by decide +kernel))))))

end Frankl.Numerics
