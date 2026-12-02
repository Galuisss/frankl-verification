import Frankl.ResidualCells.LAll
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem CCover0_0 : Covers (fun x => 0 ≤ residualSecond x) (17/25) (7/10) :=
  (checkW₂_sound (17/25) (7/10) (by decide +kernel))

end Frankl.Numerics
