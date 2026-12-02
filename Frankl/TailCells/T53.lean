import Frankl.TailCells.T52
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_254 : Covers (ScalarTail) (4161473/4194304) (8355713/8388608) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (4161473/4194304) (133199903/134217728) (by decide +kernel))
   (checkTail_sound (133199903/134217728) (66616335/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66616335/67108864) (133265437/134217728) (by decide +kernel))
   (checkTail_sound (133265437/134217728) (33324551/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (33324551/33554432) (133330971/134217728) (by decide +kernel))
   (checkTail_sound (133330971/134217728) (66681869/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66681869/67108864) (133396505/134217728) (by decide +kernel))
   (checkTail_sound (133396505/134217728) (16678659/16777216) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (16678659/16777216) (133462039/134217728) (by decide +kernel))
   (checkTail_sound (133462039/134217728) (66747403/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66747403/67108864) (133527573/134217728) (by decide +kernel))
   (checkTail_sound (133527573/134217728) (33390085/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (33390085/33554432) (133593107/134217728) (by decide +kernel))
   (checkTail_sound (133593107/134217728) (66812937/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66812937/67108864) (133658641/134217728) (by decide +kernel))
   (checkTail_sound (133658641/134217728) (8355713/8388608) (by decide +kernel))))))

end Frankl.Numerics
