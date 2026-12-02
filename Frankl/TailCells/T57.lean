import Frankl.TailCells.T56
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover11_2047 : Covers (ScalarTail) (67075073/67108864) (65535/65536) :=
  (cover_join (cover_join (cover_join (checkTail_sound (67075073/67108864) (536633351/536870912) (by decide +kernel))
   (checkTail_sound (536633351/536870912) (268333059/268435456) (by decide +kernel)))
   (cover_join (checkTail_sound (268333059/268435456) (536698885/536870912) (by decide +kernel))
   (checkTail_sound (536698885/536870912) (134182913/134217728) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (134182913/134217728) (536764419/536870912) (by decide +kernel))
   (cover_join (checkTail_sound (536764419/536870912) (1073561605/1073741824) (by decide +kernel))
   (checkTail_sound (1073561605/1073741824) (268398593/268435456) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (268398593/268435456) (1073627139/1073741824) (by decide +kernel))
   (checkTail_sound (1073627139/1073741824) (536829953/536870912) (by decide +kernel)))
   (cover_join (cover_join (checkTail_sound (536829953/536870912) (2147352579/2147483648) (by decide +kernel))
   (checkTail_sound (2147352579/2147483648) (1073692673/1073741824) (by decide +kernel)))
   (cover_join (checkTail_sound (1073692673/1073741824) (2147418113/2147483648) (by decide +kernel))
   (cover_join (checkTail_sound (2147418113/2147483648) (4294868993/4294967296) (by decide +kernel))
   (checkTail_sound (4294868993/4294967296) (65535/65536) (by decide +kernel))))))))

end Frankl.Numerics
