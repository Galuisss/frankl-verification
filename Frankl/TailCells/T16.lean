import Frankl.TailCells.T15
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_84 : Covers (ScalarTail) (688123/1048576) (2785259/4194304) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (688123/1048576) (44072639/67108864) (by decide +kernel))
   (checkTail_sound (44072639/67108864) (22052703/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (22052703/33554432) (44138173/67108864) (by decide +kernel))
   (checkTail_sound (44138173/67108864) (11042735/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11042735/16777216) (44203707/67108864) (by decide +kernel))
   (checkTail_sound (44203707/67108864) (22118237/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (22118237/33554432) (44269241/67108864) (by decide +kernel))
   (checkTail_sound (44269241/67108864) (5537751/8388608) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (5537751/8388608) (44334775/67108864) (by decide +kernel))
   (checkTail_sound (44334775/67108864) (22183771/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (22183771/33554432) (44400309/67108864) (by decide +kernel))
   (checkTail_sound (44400309/67108864) (11108269/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11108269/16777216) (44465843/67108864) (by decide +kernel))
   (checkTail_sound (44465843/67108864) (22249305/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (22249305/33554432) (44531377/67108864) (by decide +kernel))
   (checkTail_sound (44531377/67108864) (2785259/4194304) (by decide +kernel))))))

end Frankl.Numerics
