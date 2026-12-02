import Frankl.TailCells.T51
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_253 : Covers (ScalarTail) (8290179/8388608) (4161473/4194304) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (8290179/8388608) (132675631/134217728) (by decide +kernel))
   (checkTail_sound (132675631/134217728) (66354199/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66354199/67108864) (132741165/134217728) (by decide +kernel))
   (checkTail_sound (132741165/134217728) (33193483/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (33193483/33554432) (132806699/134217728) (by decide +kernel))
   (checkTail_sound (132806699/134217728) (66419733/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66419733/67108864) (132872233/134217728) (by decide +kernel))
   (checkTail_sound (132872233/134217728) (16613125/16777216) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (16613125/16777216) (132937767/134217728) (by decide +kernel))
   (checkTail_sound (132937767/134217728) (66485267/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66485267/67108864) (133003301/134217728) (by decide +kernel))
   (checkTail_sound (133003301/134217728) (33259017/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (33259017/33554432) (133068835/134217728) (by decide +kernel))
   (checkTail_sound (133068835/134217728) (66550801/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66550801/67108864) (133134369/134217728) (by decide +kernel))
   (checkTail_sound (133134369/134217728) (4161473/4194304) (by decide +kernel))))))

end Frankl.Numerics
