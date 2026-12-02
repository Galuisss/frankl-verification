import Frankl.ResidualCells.L00
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem LCover4_1 : Covers (fun x => 0 ≤ residualNumerator x) (1114487/26214400) (1114287/13107200) :=
  (cover_join (checkW_sound (1114487/26214400) (3343061/52428800) (by decide +kernel))
   (checkW_sound (3343061/52428800) (1114287/13107200) (by decide +kernel)))

end Frankl.Numerics
