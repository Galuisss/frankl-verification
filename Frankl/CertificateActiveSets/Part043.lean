import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part041
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs172 : LateInputs := ⟨(some ⟨(⟨239235636323319436134841,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨244785406547459263430767,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨242026450071870636986703,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨484052900143741275258625,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2245524980041012398526039,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-1097275455378179025222643,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs172_valid : (wideInputs172).Valid 172 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan172 : ActiveValid 172 activeNodes172 := checkActive_sound wideInputs172_valid (by decide) (by decide +kernel)
def wideInputs173 : LateInputs := ⟨(some ⟨(⟨467112865588146687659637,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨478471272646638888712165,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨236412469068448173264783,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨236412469068448396980643,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2298118128428915206176123,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-2245524980041012379511783,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs173_valid : (wideInputs173).Valid 173 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan173 : ActiveValid 173 activeNodes173 := checkActive_sound wideInputs173_valid (by decide) (by decide +kernel)
def wideInputs174 : LateInputs := ⟨(some ⟨(⟨455487176003273844147069,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨467112865588148092944831,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨230666991599459867041143,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨230666991599462896108237,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1176230510921559931322763,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-1149059064214456746067709,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs174_valid : (wideInputs174).Valid 174 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan174 : ActiveValid 174 activeNodes174 := checkActive_sound wideInputs174_valid (by decide) (by decide +kernel)
def wideInputs175 : LateInputs := ⟨(some ⟨(⟨221792547905725573955619,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨227743588001636922074895,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨449571283290072534066821,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨224785641645036330352641,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1204350134936509049053699,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-2352461021843119862638271,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs175_valid : (wideInputs175).Valid 175 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan175 : ActiveValid 175 activeNodes175 := checkActive_sound wideInputs175_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
