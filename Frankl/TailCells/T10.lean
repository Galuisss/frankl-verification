import Frankl.TailCells.T09
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover6_38 : Covers (ScalarTail) (622589/1048576) (1277945/2097152) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (622589/1048576) (19955615/33554432) (by decide +kernel))
   (checkTail_sound (19955615/33554432) (9994191/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (9994191/16777216) (20021149/33554432) (by decide +kernel))
   (checkTail_sound (20021149/33554432) (5013479/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (5013479/8388608) (20086683/33554432) (by decide +kernel))
   (checkTail_sound (20086683/33554432) (10059725/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (10059725/16777216) (20152217/33554432) (by decide +kernel))
   (checkTail_sound (20152217/33554432) (2523123/4194304) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (2523123/4194304) (20217751/33554432) (by decide +kernel))
   (checkTail_sound (20217751/33554432) (10125259/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (10125259/16777216) (20283285/33554432) (by decide +kernel))
   (checkTail_sound (20283285/33554432) (5079013/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (5079013/8388608) (20348819/33554432) (by decide +kernel))
   (checkTail_sound (20348819/33554432) (10190793/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (10190793/16777216) (20414353/33554432) (by decide +kernel))
   (checkTail_sound (20414353/33554432) (1277945/2097152) (by decide +kernel))))))

end Frankl.Numerics
