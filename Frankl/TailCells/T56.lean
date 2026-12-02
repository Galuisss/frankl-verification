import Frankl.TailCells.T55
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover11_2046 : Covers (ScalarTail) (33521153/33554432) (67075073/67108864) :=
  (cover_join (cover_join (checkTail_sound (33521153/33554432) (268201991/268435456) (by decide +kernel))
   (checkTail_sound (268201991/268435456) (134117379/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (134117379/134217728) (268267525/268435456) (by decide +kernel))
   (checkTail_sound (268267525/268435456) (67075073/67108864) (by decide +kernel))))

end Frankl.Numerics
