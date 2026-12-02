import Frankl.TailCells.T06
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover5_16 : Covers (ScalarTail) (1/2) (557055/1048576) :=
  (cover_join (cover_join (cover_join (checkTail_sound (1/2) (4227071/8388608) (by decide +kernel))
   (checkTail_sound (4227071/8388608) (2129919/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (2129919/4194304) (4292605/8388608) (by decide +kernel))
   (checkTail_sound (4292605/8388608) (1081343/2097152) (by decide +kernel))))
   (cover_join (cover_join (checkTail_sound (1081343/2097152) (4358139/8388608) (by decide +kernel))
   (checkTail_sound (4358139/8388608) (2195453/4194304) (by decide +kernel)))
   (cover_join (checkTail_sound (2195453/4194304) (4423673/8388608) (by decide +kernel))
   (checkTail_sound (4423673/8388608) (557055/1048576) (by decide +kernel)))))

end Frankl.Numerics
