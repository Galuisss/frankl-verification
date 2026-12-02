import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part037
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs156 : LateInputs := ⟨(some ⟨(⟨314626803733344919887291,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨159248159783729463219241,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨4946447822608294295883,9444732965739290427392,by decide,by decide⟩ : ℚ),(⟨633145321293862017422623,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1565614171804256057138623,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-765048378869085648726883,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs156_valid : (wideInputs156).Valid 156 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan156 : ActiveValid 156 activeNodes156 := checkActive_sound wideInputs156_valid (by decide) (by decide +kernel)
def wideInputs157 : LateInputs := ⟨(some ⟨(⟨155333872318083683197471,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨629253607466689841488389,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨625317124433262228361485,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨9770580069269723415793,18889465931478580854784,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1601736542947160207464877,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-195701771475532006869099,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs157_valid : (wideInputs157).Valid 157 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan157 : ActiveValid 157 activeNodes157 := checkActive_sound wideInputs157_valid (by decide) (by decide +kernel)
def wideInputs158 : LateInputs := ⟨(some ⟨(⟨613235180334991017648709,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨621335489272336308187285,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨154327077255968481319563,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨617308309023877581218167,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1638496012778641830408199,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-400434135736788730970069,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs158_valid : (wideInputs158).Valid 158 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan158 : ActiveValid 158 activeNodes158 := checkActive_sound wideInputs158_valid (by decide) (by decide +kernel)
def wideInputs159 : LateInputs := ⟨(some ⟨(⟨604949410013050588412133,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨613235180335005838043173,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨76139461136064579919795,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨304557844544259507372983,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-418981761686000620793599,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-819248006389311516685935,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs159_valid : (wideInputs159).Valid 159 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan159 : ActiveValid 159 activeNodes159 := checkActive_sound wideInputs159_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
