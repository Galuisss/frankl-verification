import Frankl.ResidualCells.CAll
import Frankl.CellCover

namespace Frankl.Numerics
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem RCover1_0 : Covers (fun x => 0 ≤ residualNumerator x) (7/10) (557051/655360) :=
  (cover_join (cover_join (cover_join (cover_join (cover_join (cover_join (checkW_sound (7/10) (29458427/41943040) (by decide +kernel))
   (checkW_sound (29458427/41943040) (14778363/20971520) (by decide +kernel)))
   (checkW_sound (14778363/20971520) (7438331/10485760) (by decide +kernel)))
   (cover_join (checkW_sound (7438331/10485760) (14974961/20971520) (by decide +kernel))
   (checkW_sound (14974961/20971520) (753663/1048576) (by decide +kernel))))
   (cover_join (checkW_sound (753663/1048576) (7634929/10485760) (by decide +kernel))
   (checkW_sound (7634929/10485760) (1933307/2621440) (by decide +kernel))))
   (cover_join (cover_join (checkW_sound (1933307/2621440) (7831527/10485760) (by decide +kernel))
   (checkW_sound (7831527/10485760) (3964913/5242880) (by decide +kernel)))
   (checkW_sound (3964913/5242880) (1015803/1310720) (by decide +kernel))))
   (cover_join (cover_join (checkW_sound (1015803/1310720) (4161511/5242880) (by decide +kernel))
   (checkW_sound (4161511/5242880) (425981/524288) (by decide +kernel)))
   (checkW_sound (425981/524288) (557051/655360) (by decide +kernel))))

end Frankl.Numerics
