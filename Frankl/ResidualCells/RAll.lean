import Frankl.ResidualCells.R01

namespace Frankl.Numerics

theorem RCover : Covers (fun x => 0 ≤ residualNumerator x) (7/10) (65535/65536) :=
  (cover_join RCover1_0
   RCover1_1)

end Frankl.Numerics
