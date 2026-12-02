import Frankl.TailCells.T19
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_173 : Covers (ScalarTail) (5668819/8388608) (2850793/4194304) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (5668819/8388608) (90733871/134217728) (by decide +kernel))
   (checkTail_sound (90733871/134217728) (45383319/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45383319/67108864) (90799405/134217728) (by decide +kernel))
   (checkTail_sound (90799405/134217728) (22708043/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (22708043/33554432) (90864939/134217728) (by decide +kernel))
   (checkTail_sound (90864939/134217728) (45448853/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45448853/67108864) (90930473/134217728) (by decide +kernel))
   (checkTail_sound (90930473/134217728) (11370405/16777216) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (11370405/16777216) (90996007/134217728) (by decide +kernel))
   (checkTail_sound (90996007/134217728) (45514387/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45514387/67108864) (91061541/134217728) (by decide +kernel))
   (checkTail_sound (91061541/134217728) (22773577/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (22773577/33554432) (91127075/134217728) (by decide +kernel))
   (checkTail_sound (91127075/134217728) (45579921/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (45579921/67108864) (91192609/134217728) (by decide +kernel))
   (checkTail_sound (91192609/134217728) (2850793/4194304) (by decide +kernel))))))

end Frankl.Numerics
