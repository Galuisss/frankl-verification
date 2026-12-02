import Frankl.TailCells.T21
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_175 : Covers (ScalarTail) (5734353/8388608) (360445/524288) :=
  (cover_join (cover_join (cover_join (checkTail_sound (5734353/8388608) (45907591/67108864) (by decide +kernel))
   (checkTail_sound (45907591/67108864) (22970179/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (22970179/33554432) (45973125/67108864) (by decide +kernel))
   (checkTail_sound (45973125/67108864) (11501473/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (11501473/16777216) (46038659/67108864) (by decide +kernel))
   (checkTail_sound (46038659/67108864) (23035713/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (23035713/33554432) (46104193/67108864) (by decide +kernel))
   (checkTail_sound (46104193/67108864) (360445/524288) (by decide +kernel)))))

end Frankl.Numerics
