import Frankl.TailCheck
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover5_0 : Covers (ScalarTail) (1/65536) (32783/1048576) :=
  (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (checkTail_sound (1/65536) (65535/2147483648) (by decide +kernel))
   (checkTail_sound (65535/2147483648) (49151/1073741824) (by decide +kernel)))
   (checkTail_sound (49151/1073741824) (40959/536870912) (by decide +kernel)))
   (checkTail_sound (40959/536870912) (36863/268435456) (by decide +kernel)))
   (checkTail_sound (36863/268435456) (34815/134217728) (by decide +kernel)))
   (checkTail_sound (34815/134217728) (33791/67108864) (by decide +kernel)))
   (checkTail_sound (33791/67108864) (33279/33554432) (by decide +kernel)))
   (checkTail_sound (33279/33554432) (33023/16777216) (by decide +kernel)))
   (cover_join (checkTail_sound (33023/16777216) (98813/33554432) (by decide +kernel))
   (checkTail_sound (98813/33554432) (32895/8388608) (by decide +kernel))))
   (cover_join (checkTail_sound (32895/8388608) (98557/16777216) (by decide +kernel))
   (checkTail_sound (98557/16777216) (32831/4194304) (by decide +kernel))))
   (cover_join (checkTail_sound (32831/4194304) (98429/8388608) (by decide +kernel))
   (checkTail_sound (98429/8388608) (32799/2097152) (by decide +kernel))))
   (cover_join (checkTail_sound (32799/2097152) (98365/4194304) (by decide +kernel))
   (checkTail_sound (98365/4194304) (32783/1048576) (by decide +kernel))))

end Frankl.Numerics
