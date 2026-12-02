import Frankl.ResidualCells.L02
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem LCover2_1 : Covers (fun x => 0 ≤ residualNumerator x) (1114187/6553600) (1114137/3276800) :=
  (cover_join (checkW_sound (1114187/6553600) (3342461/13107200) (by decide +kernel))
   (checkW_sound (3342461/13107200) (1114137/3276800) (by decide +kernel)))

end Frankl.Numerics
