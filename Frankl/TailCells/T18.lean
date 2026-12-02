import Frankl.TailCells.T17
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_171 : Covers (ScalarTail) (5603285/8388608) (1409013/2097152) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (5603285/8388608) (89685327/134217728) (by decide +kernel))
   (checkTail_sound (89685327/134217728) (44859047/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (44859047/67108864) (89750861/134217728) (by decide +kernel))
   (checkTail_sound (89750861/134217728) (22445907/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (22445907/33554432) (89816395/134217728) (by decide +kernel))
   (checkTail_sound (89816395/134217728) (44924581/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (44924581/67108864) (89881929/134217728) (by decide +kernel))
   (checkTail_sound (89881929/134217728) (11239337/16777216) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (11239337/16777216) (89947463/134217728) (by decide +kernel))
   (checkTail_sound (89947463/134217728) (44990115/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (44990115/67108864) (90012997/134217728) (by decide +kernel))
   (checkTail_sound (90012997/134217728) (22511441/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (22511441/33554432) (90078531/134217728) (by decide +kernel))
   (checkTail_sound (90078531/134217728) (45055649/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45055649/67108864) (90144065/134217728) (by decide +kernel))
   (checkTail_sound (90144065/134217728) (1409013/2097152) (by decide +kernel))))))

end Frankl.Numerics
