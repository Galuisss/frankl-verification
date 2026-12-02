import Frankl.TailCells.T46
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_501 : Covers (ScalarTail) (16416523/16777216) (8224645/8388608) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (16416523/16777216) (262697135/268435456) (by decide +kernel))
   (checkTail_sound (262697135/268435456) (131364951/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131364951/134217728) (262762669/268435456) (by decide +kernel))
   (checkTail_sound (262762669/268435456) (65698859/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65698859/67108864) (262828203/268435456) (by decide +kernel))
   (checkTail_sound (262828203/268435456) (131430485/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131430485/134217728) (262893737/268435456) (by decide +kernel))
   (checkTail_sound (262893737/268435456) (32865813/33554432) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (32865813/33554432) (262959271/268435456) (by decide +kernel))
   (checkTail_sound (262959271/268435456) (131496019/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131496019/134217728) (263024805/268435456) (by decide +kernel))
   (checkTail_sound (263024805/268435456) (65764393/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65764393/67108864) (263090339/268435456) (by decide +kernel))
   (checkTail_sound (263090339/268435456) (131561553/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131561553/134217728) (263155873/268435456) (by decide +kernel))
   (checkTail_sound (263155873/268435456) (8224645/8388608) (by decide +kernel))))))

end Frankl.Numerics
