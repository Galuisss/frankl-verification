import Frankl.TailCells.T00
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover5_1 : Covers (ScalarTail) (32783/1048576) (32775/524288) :=
  (cover_join (checkTail_sound (32783/1048576) (98333/2097152) (by decide +kernel))
   (checkTail_sound (98333/2097152) (32775/524288) (by decide +kernel)))

end Frankl.Numerics
