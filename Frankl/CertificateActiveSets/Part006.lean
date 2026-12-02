import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part004
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs24 : LateInputs := ⟨(some ⟨(⟨221792547905725573955619,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨227743588001636922074895,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨449571283290072534066821,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨224785641645036330352641,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨2352461021843119862638271,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1204350134936509049053699,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs24_valid : (wideInputs24).Valid 24 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan24 : ActiveValid 24 activeNodes24 := checkActive_sound wideInputs24_valid (by decide) (by decide +kernel)
def wideInputs25 : LateInputs := ⟨(some ⟨(⟨455487176003273844147069,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨467112865588148092944831,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨230666991599459867041143,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨230666991599462896108237,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1149059064214456746067709,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨1176230510921559931322763,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs25_valid : (wideInputs25).Valid 25 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan25 : ActiveValid 25 activeNodes25 := checkActive_sound wideInputs25_valid (by decide) (by decide +kernel)
def wideInputs26 : LateInputs := ⟨(some ⟨(⟨467112865588146687659637,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨478471272646638888712165,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨236412469068448173264783,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨236412469068448396980643,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨2245524980041012379511783,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨2298118128428915206176123,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs26_valid : (wideInputs26).Valid 26 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan26 : ActiveValid 26 activeNodes26 := checkActive_sound wideInputs26_valid (by decide) (by decide +kernel)
def wideInputs27 : LateInputs := ⟨(some ⟨(⟨239235636323319436134841,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨244785406547459263430767,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨242026450071870636986703,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨484052900143741275258625,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1097275455378179025222643,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨2245524980041012398526039,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs27_valid : (wideInputs27).Valid 27 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan27 : ActiveValid 27 activeNodes27 := checkActive_sound wideInputs27_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
