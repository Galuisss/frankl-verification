import Frankl.TailCells.T41
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_496 : Covers (ScalarTail) (1015793/1048576) (16285455/16777216) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (1015793/1048576) (260075775/268435456) (by decide +kernel))
   (checkTail_sound (260075775/268435456) (130054271/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130054271/134217728) (260141309/268435456) (by decide +kernel))
   (checkTail_sound (260141309/268435456) (65043519/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65043519/67108864) (260206843/268435456) (by decide +kernel))
   (checkTail_sound (260206843/268435456) (130119805/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130119805/134217728) (260272377/268435456) (by decide +kernel))
   (checkTail_sound (260272377/268435456) (32538143/33554432) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (32538143/33554432) (260337911/268435456) (by decide +kernel))
   (checkTail_sound (260337911/268435456) (130185339/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130185339/134217728) (260403445/268435456) (by decide +kernel))
   (checkTail_sound (260403445/268435456) (65109053/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65109053/67108864) (260468979/268435456) (by decide +kernel))
   (checkTail_sound (260468979/268435456) (130250873/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130250873/134217728) (260534513/268435456) (by decide +kernel))
   (checkTail_sound (260534513/268435456) (16285455/16777216) (by decide +kernel))))))

end Frankl.Numerics
