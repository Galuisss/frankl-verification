import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part001
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs12 : LateInputs := ⟨(some ⟨(⟨68596724541236242251003,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨145378831360473877523005,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨282636772620769965049741,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨70659193155192491263097,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨3223188767884873058640017,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨3326402083517833349796103,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs12_valid : (wideInputs12).Valid 12 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan12 : ActiveValid 12 activeNodes12 := checkActive_sound wideInputs12_valid (by decide) (by decide +kernel)
def wideInputs13 : LateInputs := ⟨(some ⟨(⟨290757662720943761752385,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨306630671793497310553753,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨74688550053205344371183,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨298754200212822291688815,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨3127115535402032647424297,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨3223188767884877437592685,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs13_valid : (wideInputs13).Valid 13 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan13 : ActiveValid 13 activeNodes13 := checkActive_sound wideInputs13_valid (by decide) (by decide +kernel)
def wideInputs14 : LateInputs := ⟨(some ⟨(⟨153315335896748575450869,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨161019527794386924894983,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨157195528049743246192877,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨19649441006217906449903,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨3037191135587766672845255,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1563557767701016534424417,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs14_valid : (wideInputs14).Valid 14 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan14 : ActiveValid 14 activeNodes14 := checkActive_sound wideInputs14_valid (by decide) (by decide +kernel)
def wideInputs15 : LateInputs := ⟨(some ⟨(⟨10063720487149181578117,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨168505745624402787487947,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨164789062083778022217865,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨164789062083778022277453,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1476308195758501503132931,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨1518595567793883597262459,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs15_valid : (wideInputs15).Valid 15 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan15 : ActiveValid 15 activeNodes15 := checkActive_sound wideInputs15_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
