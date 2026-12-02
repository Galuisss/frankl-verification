import Frankl.TailCells.T44
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover9_499 : Covers (ScalarTail) (16350989/16777216) (4095939/4194304) :=
  (cover_join (cover_join (cover_join (cover_join (checkTail_sound (16350989/16777216) (261648591/268435456) (by decide +kernel))
   (checkTail_sound (261648591/268435456) (130840679/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130840679/134217728) (261714125/268435456) (by decide +kernel))
   (checkTail_sound (261714125/268435456) (65436723/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65436723/67108864) (261779659/268435456) (by decide +kernel))
   (checkTail_sound (261779659/268435456) (130906213/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130906213/134217728) (261845193/268435456) (by decide +kernel))
   (checkTail_sound (261845193/268435456) (32734745/33554432) (by decide +kernel)))))
   (cover_join (cover_join (cover_join (checkTail_sound (32734745/33554432) (261910727/268435456) (by decide +kernel))
   (checkTail_sound (261910727/268435456) (130971747/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (130971747/134217728) (261976261/268435456) (by decide +kernel))
   (checkTail_sound (261976261/268435456) (65502257/67108864) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (65502257/67108864) (262041795/268435456) (by decide +kernel))
   (checkTail_sound (262041795/268435456) (131037281/134217728) (by decide +kernel)))
   (cover_join (checkTail_sound (131037281/134217728) (262107329/268435456) (by decide +kernel))
   (checkTail_sound (262107329/268435456) (4095939/4194304) (by decide +kernel))))))

end Frankl.Numerics
