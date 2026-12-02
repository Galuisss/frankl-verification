import Frankl.TailCells.T35
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover7_121 : Covers (ScalarTail) (3964871/4194304) (1998819/2097152) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (3964871/4194304) (63470703/67108864) (by decide +kernel))
   (checkTail_sound (63470703/67108864) (31751735/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (31751735/33554432) (63536237/67108864) (by decide +kernel))
   (checkTail_sound (63536237/67108864) (15892251/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (15892251/16777216) (63601771/67108864) (by decide +kernel))
   (checkTail_sound (63601771/67108864) (31817269/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (31817269/33554432) (63667305/67108864) (by decide +kernel))
   (checkTail_sound (63667305/67108864) (7962509/8388608) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (7962509/8388608) (63732839/67108864) (by decide +kernel))
   (checkTail_sound (63732839/67108864) (31882803/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (31882803/33554432) (63798373/67108864) (by decide +kernel))
   (checkTail_sound (63798373/67108864) (15957785/16777216) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (15957785/16777216) (63863907/67108864) (by decide +kernel))
   (checkTail_sound (63863907/67108864) (31948337/33554432) (by decide +kernel)))
   (cover_join (checkTail_sound (31948337/33554432) (63929441/67108864) (by decide +kernel))
   (checkTail_sound (63929441/67108864) (1998819/2097152) (by decide +kernel))))))

end Frankl.Numerics
