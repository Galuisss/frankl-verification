import Frankl.TailCells.T01
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem TCover4_1 : Covers (ScalarTail) (32775/524288) (32771/262144) :=
  (cover_join (cover_join (checkTail_sound (32775/524288) (163867/2097152) (by decide +kernel))
   (checkTail_sound (163867/2097152) (98317/1048576) (by decide +kernel)))
   (cover_join (checkTail_sound (98317/1048576) (229401/2097152) (by decide +kernel))
   (checkTail_sound (229401/2097152) (32771/262144) (by decide +kernel))))

end Frankl.Numerics
