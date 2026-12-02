import Frankl.TailCells.T42
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_497 : Covers (ScalarTail) (16285455/16777216) (8159111/8388608) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (16285455/16777216) (260600047/268435456) (by decide +kernel))
   (checkTail_sound (260600047/268435456) (130316407/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130316407/134217728) (260665581/268435456) (by decide +kernel))
   (checkTail_sound (260665581/268435456) (65174587/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65174587/67108864) (260731115/268435456) (by decide +kernel))
   (checkTail_sound (260731115/268435456) (130381941/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130381941/134217728) (260796649/268435456) (by decide +kernel))
   (checkTail_sound (260796649/268435456) (32603677/33554432) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (32603677/33554432) (260862183/268435456) (by decide +kernel))
   (checkTail_sound (260862183/268435456) (130447475/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130447475/134217728) (260927717/268435456) (by decide +kernel))
   (checkTail_sound (260927717/268435456) (65240121/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65240121/67108864) (260993251/268435456) (by decide +kernel))
   (checkTail_sound (260993251/268435456) (130513009/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130513009/134217728) (261058785/268435456) (by decide +kernel))
   (checkTail_sound (261058785/268435456) (8159111/8388608) (by decide +kernel))))))

end Frankl.Numerics
