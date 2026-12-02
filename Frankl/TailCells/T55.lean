import Frankl.TailCells.T54
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover10_1022 : Covers (ScalarTail) (16744193/16777216) (33521153/33554432) :=
  (cover_join (cover_join (checkTail_sound (16744193/16777216) (133986311/134217728) (by decide +kernel))
   (cover_join (checkTail_sound (133986311/134217728) (268005389/268435456) (by decide +kernel))
   (checkTail_sound (268005389/268435456) (67009539/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (67009539/67108864) (268070923/268435456) (by decide +kernel))
   (checkTail_sound (268070923/268435456) (134051845/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (134051845/134217728) (268136457/268435456) (by decide +kernel))
   (checkTail_sound (268136457/268435456) (33521153/33554432) (by decide +kernel)))))

end Frankl.Numerics
