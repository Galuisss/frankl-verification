import Frankl.TailCells.T53
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_510 : Covers (ScalarTail) (8355713/8388608) (16744193/16777216) :=
  (cover_join (cover_join (cover_join (checkTail_sound (8355713/8388608) (133724175/134217728) (by decide +kernel))
   (checkTail_sound (133724175/134217728) (66878471/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66878471/67108864) (133789709/134217728) (by decide +kernel))
   (checkTail_sound (133789709/134217728) (33455619/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (33455619/33554432) (133855243/134217728) (by decide +kernel))
   (checkTail_sound (133855243/134217728) (66944005/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66944005/67108864) (133920777/134217728) (by decide +kernel))
   (checkTail_sound (133920777/134217728) (16744193/16777216) (by decide +kernel)))))

end Frankl.Numerics
