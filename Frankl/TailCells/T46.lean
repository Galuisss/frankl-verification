import Frankl.TailCells.T45
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_500 : Covers (ScalarTail) (4095939/4194304) (16416523/16777216) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (4095939/4194304) (262172863/268435456) (by decide +kernel))
   (checkTail_sound (262172863/268435456) (131102815/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131102815/134217728) (262238397/268435456) (by decide +kernel))
   (checkTail_sound (262238397/268435456) (65567791/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65567791/67108864) (262303931/268435456) (by decide +kernel))
   (checkTail_sound (262303931/268435456) (131168349/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131168349/134217728) (262369465/268435456) (by decide +kernel))
   (checkTail_sound (262369465/268435456) (32800279/33554432) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (32800279/33554432) (262434999/268435456) (by decide +kernel))
   (checkTail_sound (262434999/268435456) (131233883/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131233883/134217728) (262500533/268435456) (by decide +kernel))
   (checkTail_sound (262500533/268435456) (65633325/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65633325/67108864) (262566067/268435456) (by decide +kernel))
   (checkTail_sound (262566067/268435456) (131299417/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131299417/134217728) (262631601/268435456) (by decide +kernel))
   (checkTail_sound (262631601/268435456) (16416523/16777216) (by decide +kernel))))))

end Frankl.Numerics
