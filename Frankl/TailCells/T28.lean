import Frankl.TailCells.T27
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover6_47 : Covers (ScalarTail) (1540081/2097152) (98303/131072) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (1540081/2097152) (24674063/33554432) (by decide +kernel))
   (checkTail_sound (24674063/33554432) (12353415/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (12353415/16777216) (24739597/33554432) (by decide +kernel))
   (checkTail_sound (24739597/33554432) (6193091/8388608) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (6193091/8388608) (24805131/33554432) (by decide +kernel))
   (checkTail_sound (24805131/33554432) (12418949/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (12418949/16777216) (24870665/33554432) (by decide +kernel))
   (checkTail_sound (24870665/33554432) (3112929/4194304) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (3112929/4194304) (24936199/33554432) (by decide +kernel))
   (checkTail_sound (24936199/33554432) (12484483/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (12484483/16777216) (25001733/33554432) (by decide +kernel))
   (checkTail_sound (25001733/33554432) (6258625/8388608) (by decide +kernel))))
   (cover_join (checkTail_sound (6258625/8388608) (12550017/16777216) (by decide +kernel))
   (checkTail_sound (12550017/16777216) (98303/131072) (by decide +kernel)))))

end Frankl.Numerics
