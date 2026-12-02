import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part008
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs40 : LateInputs := ⟨(some ⟨(⟨604949410013050588412133,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨613235180335005838043173,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨76139461136064579919795,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨304557844544259507372983,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨819248006389311516685935,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨418981761686000620793599,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs40_valid : (wideInputs40).Valid 40 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan40 : ActiveValid 40 activeNodes40 := checkActive_sound wideInputs40_valid (by decide) (by decide +kernel)
def wideInputs41 : LateInputs := ⟨(some ⟨(⟨613235180334991017648709,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨621335489272336308187285,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨154327077255968481319563,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨617308309023877581218167,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨400434135736788730970069,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨1638496012778641830408199,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs41_valid : (wideInputs41).Valid 41 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan41 : ActiveValid 41 activeNodes41 := checkActive_sound wideInputs41_valid (by decide) (by decide +kernel)
def wideInputs42 : LateInputs := ⟨(some ⟨(⟨155333872318083683197471,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨629253607466689841488389,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨625317124433262228361485,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨9770580069269723415793,18889465931478580854784,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨195701771475532006869099,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨1601736542947160207464877,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs42_valid : (wideInputs42).Valid 42 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan42 : ActiveValid 42 activeNodes42 := checkActive_sound wideInputs42_valid (by decide) (by decide +kernel)
def wideInputs43 : LateInputs := ⟨(some ⟨(⟨314626803733344919887291,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨159248159783729463219241,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨4946447822608294295883,9444732965739290427392,by decide,by decide⟩ : ℚ),(⟨633145321293862017422623,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨765048378869085648726883,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨1565614171804256057138623,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs43_valid : (wideInputs43).Valid 43 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan43 : ActiveValid 43 activeNodes43 := checkActive_sound wideInputs43_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
