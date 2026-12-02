import Frankl.TailCells.T50
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_505 : Covers (ScalarTail) (16547591/16777216) (8290179/8388608) :=
  (cover_join (cover_join (cover_join (checkTail_sound (16547591/16777216) (132413495/134217728) (by decide +kernel))
   (checkTail_sound (132413495/134217728) (66223131/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66223131/67108864) (132479029/134217728) (by decide +kernel))
   (checkTail_sound (132479029/134217728) (33127949/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (33127949/33554432) (132544563/134217728) (by decide +kernel))
   (checkTail_sound (132544563/134217728) (66288665/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66288665/67108864) (132610097/134217728) (by decide +kernel))
   (checkTail_sound (132610097/134217728) (8290179/8388608) (by decide +kernel)))))

end Frankl.Numerics
