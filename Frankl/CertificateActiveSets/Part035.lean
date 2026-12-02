import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part033
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs140 : LateInputs := ⟨(some ⟨(⟨91661979360093474640481,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨738489627035030583315111,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨735910807703198470557075,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨183977701925814093080191,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1053243310168367609349769,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-1024320260326321533644547,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs140_valid : (wideInputs140).Valid 140 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan140 : ActiveValid 140 activeNodes140 := checkActive_sound wideInputs140_valid (by decide) (by decide +kernel)
def wideInputs141 : LateInputs := ⟨(some ⟨(⟨363978358205341774975929,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨183323958720186951382319,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨730644531466582447568663,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨182661132866645703392053,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-270613223238909490501385,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-1053243310168367580908359,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs141_valid : (wideInputs141).Valid 141 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan141 : ActiveValid 141 activeNodes141 := checkActive_sound wideInputs141_valid (by decide) (by decide +kernel)
def wideInputs142 : LateInputs := ⟨(some ⟨(⟨361235403435571587586485,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨45497294775667735718397,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨725232204621668047436531,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨181308051155417018547469,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1111961944546178055684381,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-1082452892955637649888313,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs142_valid : (wideInputs142).Valid 142 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan142 : ActiveValid 142 activeNodes142 := checkActive_sound wideInputs142_valid (by decide) (by decide +kernel)
def wideInputs143 : LateInputs := ⟨(some ⟨(⟨358418287644200704548371,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨722470806871153927447515,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨359836164847276155651653,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨359836164847295000775475,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-285446006140619429331819,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-555980972273080696363195,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs143_valid : (wideInputs143).Valid 143 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan143 : ActiveValid 143 activeNodes143 := checkActive_sound wideInputs143_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
