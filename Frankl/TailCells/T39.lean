import Frankl.TailCells.T38
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover8_246 : Covers (ScalarTail) (4030405/4194304) (8093577/8388608) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (4030405/4194304) (129005727/134217728) (by decide +kernel))
   (checkTail_sound (129005727/134217728) (64519247/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64519247/67108864) (129071261/134217728) (by decide +kernel))
   (checkTail_sound (129071261/134217728) (32276007/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (32276007/33554432) (129136795/134217728) (by decide +kernel))
   (checkTail_sound (129136795/134217728) (64584781/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64584781/67108864) (129202329/134217728) (by decide +kernel))
   (checkTail_sound (129202329/134217728) (16154387/16777216) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (16154387/16777216) (129267863/134217728) (by decide +kernel))
   (checkTail_sound (129267863/134217728) (64650315/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64650315/67108864) (129333397/134217728) (by decide +kernel))
   (checkTail_sound (129333397/134217728) (32341541/33554432) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (32341541/33554432) (129398931/134217728) (by decide +kernel))
   (checkTail_sound (129398931/134217728) (64715849/67108864) (by decide +kernel)))
   (cover_join (checkTail_sound (64715849/67108864) (129464465/134217728) (by decide +kernel))
   (checkTail_sound (129464465/134217728) (8093577/8388608) (by decide +kernel))))))

end Frankl.Numerics
