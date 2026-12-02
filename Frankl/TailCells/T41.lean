import Frankl.TailCells.T40
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_495 : Covers (ScalarTail) (16219921/16777216) (1015793/1048576) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (16219921/16777216) (259551503/268435456) (by decide +kernel))
   (checkTail_sound (259551503/268435456) (129792135/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (129792135/134217728) (259617037/268435456) (by decide +kernel))
   (checkTail_sound (259617037/268435456) (64912451/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (64912451/67108864) (259682571/268435456) (by decide +kernel))
   (checkTail_sound (259682571/268435456) (129857669/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (129857669/134217728) (259748105/268435456) (by decide +kernel))
   (checkTail_sound (259748105/268435456) (32472609/33554432) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (32472609/33554432) (259813639/268435456) (by decide +kernel))
   (checkTail_sound (259813639/268435456) (129923203/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (129923203/134217728) (259879173/268435456) (by decide +kernel))
   (checkTail_sound (259879173/268435456) (64977985/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (64977985/67108864) (259944707/268435456) (by decide +kernel))
   (checkTail_sound (259944707/268435456) (129988737/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (129988737/134217728) (260010241/268435456) (by decide +kernel))
   (checkTail_sound (260010241/268435456) (1015793/1048576) (by decide +kernel))))))

end Frankl.Numerics
