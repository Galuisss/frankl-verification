import Frankl.TailCells.T49
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_504 : Covers (ScalarTail) (2064353/2097152) (16547591/16777216) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (2064353/2097152) (264269951/268435456) (by decide +kernel))
   (checkTail_sound (264269951/268435456) (132151359/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (132151359/134217728) (264335485/268435456) (by decide +kernel))
   (checkTail_sound (264335485/268435456) (66092063/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (66092063/67108864) (264401019/268435456) (by decide +kernel))
   (checkTail_sound (264401019/268435456) (132216893/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (132216893/134217728) (264466553/268435456) (by decide +kernel))
   (checkTail_sound (264466553/268435456) (33062415/33554432) (by decide +kernel)))))
   (cover_join (cover_join (checkTail_sound (33062415/33554432) (132282427/134217728) (by decide +kernel))
   (checkTail_sound (132282427/134217728) (66157597/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (66157597/67108864) (132347961/134217728) (by decide +kernel))
   (checkTail_sound (132347961/134217728) (16547591/16777216) (by decide +kernel)))))

end Frankl.Numerics
