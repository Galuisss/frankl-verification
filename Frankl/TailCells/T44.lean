import Frankl.TailCells.T43
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_498 : Covers (ScalarTail) (8159111/8388608) (16350989/16777216) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (8159111/8388608) (261124319/268435456) (by decide +kernel))
   (checkTail_sound (261124319/268435456) (130578543/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130578543/134217728) (261189853/268435456) (by decide +kernel))
   (checkTail_sound (261189853/268435456) (65305655/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65305655/67108864) (261255387/268435456) (by decide +kernel))
   (checkTail_sound (261255387/268435456) (130644077/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130644077/134217728) (261320921/268435456) (by decide +kernel))
   (checkTail_sound (261320921/268435456) (32669211/33554432) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (32669211/33554432) (261386455/268435456) (by decide +kernel))
   (checkTail_sound (261386455/268435456) (130709611/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130709611/134217728) (261451989/268435456) (by decide +kernel))
   (checkTail_sound (261451989/268435456) (65371189/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65371189/67108864) (261517523/268435456) (by decide +kernel))
   (checkTail_sound (261517523/268435456) (130775145/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130775145/134217728) (261583057/268435456) (by decide +kernel))
   (checkTail_sound (261583057/268435456) (16350989/16777216) (by decide +kernel))))))

end Frankl.Numerics
