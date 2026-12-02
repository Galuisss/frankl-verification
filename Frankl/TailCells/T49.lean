import Frankl.TailCells.T48
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_503 : Covers (ScalarTail) (16482057/16777216) (2064353/2097152) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (16482057/16777216) (263745679/268435456) (by decide +kernel))
   (checkTail_sound (263745679/268435456) (131889223/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131889223/134217728) (263811213/268435456) (by decide +kernel))
   (checkTail_sound (263811213/268435456) (65960995/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65960995/67108864) (263876747/268435456) (by decide +kernel))
   (checkTail_sound (263876747/268435456) (131954757/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131954757/134217728) (263942281/268435456) (by decide +kernel))
   (checkTail_sound (263942281/268435456) (32996881/33554432) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (32996881/33554432) (264007815/268435456) (by decide +kernel))
   (checkTail_sound (264007815/268435456) (132020291/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (132020291/134217728) (264073349/268435456) (by decide +kernel))
   (checkTail_sound (264073349/268435456) (66026529/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (66026529/67108864) (264138883/268435456) (by decide +kernel))
   (checkTail_sound (264138883/268435456) (132085825/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (132085825/134217728) (264204417/268435456) (by decide +kernel))
   (checkTail_sound (264204417/268435456) (2064353/2097152) (by decide +kernel))))))

end Frankl.Numerics
