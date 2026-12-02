import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part032
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs136 : LateInputs := ⟨(some ⟨(⟨753212761623433090797813,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨757838672787153177298285,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨377771575795713783086207,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨755543151591433601825519,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-939149428368408402141253,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-911254193990192558984497,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs136_valid : (wideInputs136).Valid 136 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan136 : ActiveValid 136 activeNodes136 := checkActive_sound wideInputs136_valid (by decide) (by decide +kernel)
def wideInputs137 : LateInputs := ⟨(some ⟨(⟨748446778164664328883887,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨188303190405864840932545,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨187711838602669568786229,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨750847354410678275147713,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-967284880677519831188817,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-939149428368370005877379,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs137_valid : (wideInputs137).Valid 137 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan137 : ActiveValid 137 activeNodes137 := checkActive_sound wideInputs137_valid (by decide) (by decide +kernel)
def wideInputs138 : LateInputs := ⟨(some ⟨(⟨743539494417148999623077,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨748446778164664329572595,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨373005438855515028853931,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨746010877711030149393313,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-248917847099741656131887,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-483642440338759914676549,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs138_valid : (wideInputs138).Valid 138 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan138 : ActiveValid 138 activeNodes138 := checkActive_sound wideInputs138_valid (by decide) (by decide +kernel)
def wideInputs139 : LateInputs := ⟨(some ⟨(⟨738489627035030410520721,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨371769747208574732193243,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨370516233058634959842915,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨370516233058636686192519,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1024320260326322078484541,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-124458923549870744475145,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs139_valid : (wideInputs139).Valid 139 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan139 : ActiveValid 139 activeNodes139 := checkActive_sound wideInputs139_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
