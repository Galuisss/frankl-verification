import Frankl.TailCells.T47
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_502 : Covers (ScalarTail) (8224645/8388608) (16482057/16777216) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (8224645/8388608) (263221407/268435456) (by decide +kernel))
   (checkTail_sound (263221407/268435456) (131627087/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131627087/134217728) (263286941/268435456) (by decide +kernel))
   (checkTail_sound (263286941/268435456) (65829927/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65829927/67108864) (263352475/268435456) (by decide +kernel))
   (checkTail_sound (263352475/268435456) (131692621/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131692621/134217728) (263418009/268435456) (by decide +kernel))
   (checkTail_sound (263418009/268435456) (32931347/33554432) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (32931347/33554432) (263483543/268435456) (by decide +kernel))
   (checkTail_sound (263483543/268435456) (131758155/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131758155/134217728) (263549077/268435456) (by decide +kernel))
   (checkTail_sound (263549077/268435456) (65895461/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65895461/67108864) (263614611/268435456) (by decide +kernel))
   (checkTail_sound (263614611/268435456) (131823689/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131823689/134217728) (263680145/268435456) (by decide +kernel))
   (checkTail_sound (263680145/268435456) (16482057/16777216) (by decide +kernel))))))

end Frankl.Numerics
