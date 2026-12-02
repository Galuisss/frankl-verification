import Frankl.TailCells.T24
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_90 : Covers (ScalarTail) (1474547/2097152) (2981861/4194304) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (1474547/2097152) (47218271/67108864) (by decide +kernel))
   (checkTail_sound (47218271/67108864) (23625519/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23625519/33554432) (47283805/67108864) (by decide +kernel))
   (checkTail_sound (47283805/67108864) (11829143/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11829143/16777216) (47349339/67108864) (by decide +kernel))
   (checkTail_sound (47349339/67108864) (23691053/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23691053/33554432) (47414873/67108864) (by decide +kernel))
   (checkTail_sound (47414873/67108864) (5930955/8388608) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (5930955/8388608) (47480407/67108864) (by decide +kernel))
   (checkTail_sound (47480407/67108864) (23756587/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23756587/33554432) (47545941/67108864) (by decide +kernel))
   (checkTail_sound (47545941/67108864) (11894677/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11894677/16777216) (47611475/67108864) (by decide +kernel))
   (checkTail_sound (47611475/67108864) (23822121/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23822121/33554432) (47677009/67108864) (by decide +kernel))
   (checkTail_sound (47677009/67108864) (2981861/4194304) (by decide +kernel))))))

end Frankl.Numerics
