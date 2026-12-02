import Frankl.TailCells.T39
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_494 : Covers (ScalarTail) (8093577/8388608) (16219921/16777216) :=
  (cover_join (cover_join (cover_join (checkTail_sound (8093577/8388608) (129529999/134217728) (by decide +kernel))
   (checkTail_sound (129529999/134217728) (64781383/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64781383/67108864) (129595533/134217728) (by decide +kernel))
   (checkTail_sound (129595533/134217728) (32407075/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (32407075/33554432) (129661067/134217728) (by decide +kernel))
   (checkTail_sound (129661067/134217728) (64846917/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64846917/67108864) (129726601/134217728) (by decide +kernel))
   (checkTail_sound (129726601/134217728) (16219921/16777216) (by decide +kernel)))))

end Frankl.Numerics
