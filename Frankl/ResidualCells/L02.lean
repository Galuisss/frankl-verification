import Frankl.ResidualCells.L01
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem LCover3_1 : Covers (fun x => 0 ≤ residualNumerator x) (1114287/13107200) (1114187/6553600) :=
  (cover_join (checkW_sound (1114287/13107200) (3342661/26214400) (by decide +kernel))
   (checkW_sound (3342661/26214400) (1114187/6553600) (by decide +kernel)))

end Frankl.Numerics
