import Frankl.TailCells.T32
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover6_58 : Covers (ScalarTail) (950259/1048576) (1933285/2097152) :=
  (cover_join (cover_join (checkTail_sound (950259/1048576) (7634839/8388608) (by decide +kernel))
   (cover_join (checkTail_sound (7634839/8388608) (15302445/16777216) (by decide +kernel))
   (checkTail_sound (15302445/16777216) (3833803/4194304) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (3833803/4194304) (15367979/16777216) (by decide +kernel))
   (checkTail_sound (15367979/16777216) (7700373/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (7700373/8388608) (15433513/16777216) (by decide +kernel))
   (checkTail_sound (15433513/16777216) (1933285/2097152) (by decide +kernel)))))

end Frankl.Numerics
