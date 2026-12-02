import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part012
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs56 : LateInputs := ⟨(some ⟨(⟨358418287644200704548371,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨722470806871153927447515,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨359836164847276155651653,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨359836164847295000775475,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨555980972273080696363195,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨285446006140619429331819,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs56_valid : (wideInputs56).Valid 56 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan56 : ActiveValid 56 activeNodes56 := checkActive_sound wideInputs56_valid (by decide) (by decide +kernel)
def wideInputs57 : LateInputs := ⟨(some ⟨(⟨361235403435571587586485,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨45497294775667735718397,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨725232204621668047436531,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨181308051155417018547469,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1082452892955637649888313,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1111961944546178055684381,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs57_valid : (wideInputs57).Valid 57 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan57 : ActiveValid 57 activeNodes57 := checkActive_sound wideInputs57_valid (by decide) (by decide +kernel)
def wideInputs58 : LateInputs := ⟨(some ⟨(⟨363978358205341774975929,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨183323958720186951382319,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨730644531466582447568663,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨182661132866645703392053,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1053243310168367580908359,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨270613223238909490501385,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs58_valid : (wideInputs58).Valid 58 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan58 : ActiveValid 58 activeNodes58 := checkActive_sound wideInputs58_valid (by decide) (by decide +kernel)
def wideInputs59 : LateInputs := ⟨(some ⟨(⟨91661979360093474640481,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨738489627035030583315111,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨735910807703198470557075,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨183977701925814093080191,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1024320260326321533644547,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1053243310168367609349769,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs59_valid : (wideInputs59).Valid 59 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan59 : ActiveValid 59 activeNodes59 := checkActive_sound wideInputs59_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
