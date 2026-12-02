import Frankl.TailCells.T28
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover5_24 : Covers (ScalarTail) (98303/131072) (819191/1048576) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (98303/131072) (12615551/16777216) (by decide +kernel))
   (checkTail_sound (12615551/16777216) (6324159/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (6324159/8388608) (12681085/16777216) (by decide +kernel))
   (checkTail_sound (12681085/16777216) (3178463/4194304) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (3178463/4194304) (12746619/16777216) (by decide +kernel))
   (checkTail_sound (12746619/16777216) (6389693/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (6389693/8388608) (12812153/16777216) (by decide +kernel))
   (checkTail_sound (12812153/16777216) (1605615/2097152) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (1605615/2097152) (12877687/16777216) (by decide +kernel))
   (checkTail_sound (12877687/16777216) (6455227/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (6455227/8388608) (12943221/16777216) (by decide +kernel))
   (checkTail_sound (12943221/16777216) (3243997/4194304) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (3243997/4194304) (13008755/16777216) (by decide +kernel))
   (checkTail_sound (13008755/16777216) (6520761/8388608) (by decide +kernel)))
   (cover_join (checkTail_sound (6520761/8388608) (13074289/16777216) (by decide +kernel))
   (checkTail_sound (13074289/16777216) (819191/1048576) (by decide +kernel))))))

end Frankl.Numerics
