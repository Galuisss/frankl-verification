import Frankl.TailCells.T37
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_245 : Covers (ScalarTail) (8028043/8388608) (4030405/4194304) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (8028043/8388608) (128481455/134217728) (by decide +kernel))
   (checkTail_sound (128481455/134217728) (64257111/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64257111/67108864) (128546989/134217728) (by decide +kernel))
   (checkTail_sound (128546989/134217728) (32144939/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (32144939/33554432) (128612523/134217728) (by decide +kernel))
   (checkTail_sound (128612523/134217728) (64322645/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64322645/67108864) (128678057/134217728) (by decide +kernel))
   (checkTail_sound (128678057/134217728) (16088853/16777216) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (16088853/16777216) (128743591/134217728) (by decide +kernel))
   (checkTail_sound (128743591/134217728) (64388179/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64388179/67108864) (128809125/134217728) (by decide +kernel))
   (checkTail_sound (128809125/134217728) (32210473/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (32210473/33554432) (128874659/134217728) (by decide +kernel))
   (checkTail_sound (128874659/134217728) (64453713/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64453713/67108864) (128940193/134217728) (by decide +kernel))
   (checkTail_sound (128940193/134217728) (4030405/4194304) (by decide +kernel))))))

end Frankl.Numerics
