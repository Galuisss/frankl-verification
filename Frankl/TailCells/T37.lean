import Frankl.TailCells.T36
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_244 : Covers (ScalarTail) (1998819/2097152) (8028043/8388608) :=
  (cover_join (cover_join (cover_join (checkTail_sound (1998819/2097152) (63994975/67108864) (by decide +kernel))
   (checkTail_sound (63994975/67108864) (32013871/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (32013871/33554432) (64060509/67108864) (by decide +kernel))
   (checkTail_sound (64060509/67108864) (16023319/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (16023319/16777216) (64126043/67108864) (by decide +kernel))
   (checkTail_sound (64126043/67108864) (32079405/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (32079405/33554432) (64191577/67108864) (by decide +kernel))
   (cover_join (checkTail_sound (64191577/67108864) (128415921/134217728) (by decide +kernel))
   (checkTail_sound (128415921/134217728) (8028043/8388608) (by decide +kernel))))))

end Frankl.Numerics
