import Frankl.ArcChecks
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem MCover0_0 : Covers (fun x => Real.sqrt (baselineQ-deficit x x) ≤ 13/100) (57/100) (139/200) :=
  (cover_join (cover_join (checkAmplitude_sound (57/100) (481/800) (by decide +kernel))
   (checkAmplitude_sound (481/800) (253/400) (by decide +kernel)))
   (checkAmplitude_sound (253/400) (139/200) (by decide +kernel)))

end Frankl.Numerics
