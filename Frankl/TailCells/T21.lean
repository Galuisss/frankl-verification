import Frankl.TailCells.T20
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_174 : Covers (ScalarTail) (2850793/4194304) (5734353/8388608) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (2850793/4194304) (91258143/134217728) (by decide +kernel))
   (checkTail_sound (91258143/134217728) (45645455/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45645455/67108864) (91323677/134217728) (by decide +kernel))
   (checkTail_sound (91323677/134217728) (22839111/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (22839111/33554432) (91389211/134217728) (by decide +kernel))
   (checkTail_sound (91389211/134217728) (45710989/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45710989/67108864) (91454745/134217728) (by decide +kernel))
   (checkTail_sound (91454745/134217728) (11435939/16777216) (by decide +kernel)))))
   (cover_join (cover_join (checkTail_sound (11435939/16777216) (45776523/67108864) (by decide +kernel))
   (checkTail_sound (45776523/67108864) (22904645/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (22904645/33554432) (45842057/67108864) (by decide +kernel))
   (checkTail_sound (45842057/67108864) (5734353/8388608) (by decide +kernel)))))

end Frankl.Numerics
