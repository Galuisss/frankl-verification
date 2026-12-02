import Frankl.TailCells.T18
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_172 : Covers (ScalarTail) (1409013/2097152) (5668819/8388608) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (1409013/2097152) (90209599/134217728) (by decide +kernel))
   (checkTail_sound (90209599/134217728) (45121183/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45121183/67108864) (90275133/134217728) (by decide +kernel))
   (checkTail_sound (90275133/134217728) (22576975/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (22576975/33554432) (90340667/134217728) (by decide +kernel))
   (checkTail_sound (90340667/134217728) (45186717/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45186717/67108864) (90406201/134217728) (by decide +kernel))
   (checkTail_sound (90406201/134217728) (11304871/16777216) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (11304871/16777216) (90471735/134217728) (by decide +kernel))
   (checkTail_sound (90471735/134217728) (45252251/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45252251/67108864) (90537269/134217728) (by decide +kernel))
   (checkTail_sound (90537269/134217728) (22642509/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (22642509/33554432) (90602803/134217728) (by decide +kernel))
   (checkTail_sound (90602803/134217728) (45317785/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45317785/67108864) (90668337/134217728) (by decide +kernel))
   (checkTail_sound (90668337/134217728) (5668819/8388608) (by decide +kernel))))))

end Frankl.Numerics
