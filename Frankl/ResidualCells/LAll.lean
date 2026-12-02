import Frankl.ResidualCells.L04

namespace Frankl.Numerics

theorem LCover : Covers (fun x => 0 ≤ residualNumerator x) (1/65536) (17/25) :=
  (cover_join (cover_join (cover_join (cover_join LCover4_0
   LCover4_1)
   LCover3_1)
   LCover2_1)
   LCover1_1)

end Frankl.Numerics
