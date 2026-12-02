import Frankl.ResidualCells.R00
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem RCover1_1 : Covers (fun x => 0 ≤ residualNumerator x) (557051/655360) (65535/65536) :=
  (cover_join (cover_join (checkW_sound (557051/655360) (2326503/2621440) (by decide +kernel))
   (checkW_sound (2326503/2621440) (1212401/1310720) (by decide +kernel)))
   (cover_join (checkW_sound (1212401/1310720) (2523101/2621440) (by decide +kernel))
   (cover_join (checkW_sound (2523101/2621440) (5144501/5242880) (by decide +kernel))
   (cover_join (checkW_sound (5144501/5242880) (10387301/10485760) (by decide +kernel))
   (cover_join (checkW_sound (10387301/10485760) (20872901/20971520) (by decide +kernel))
   (cover_join (checkW_sound (20872901/20971520) (41844101/41943040) (by decide +kernel))
   (cover_join (checkW_sound (41844101/41943040) (83786501/83886080) (by decide +kernel))
   (cover_join (checkW_sound (83786501/83886080) (167671301/167772160) (by decide +kernel))
   (cover_join (checkW_sound (167671301/167772160) (335440901/335544320) (by decide +kernel))
   (cover_join (checkW_sound (335440901/335544320) (670980101/671088640) (by decide +kernel))
   (checkW_sound (670980101/671088640) (65535/65536) (by decide +kernel))))))))))))

end Frankl.Numerics
