import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part013
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs60 : LateInputs := ⟨(some ⟨(⟨738489627035030410520721,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨371769747208574732193243,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨370516233058634959842915,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨370516233058636686192519,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨124458923549870744475145,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨1024320260326322078484541,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs60_valid : (wideInputs60).Valid 60 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan60 : ActiveValid 60 activeNodes60 := checkActive_sound wideInputs60_valid (by decide) (by decide +kernel)
def wideInputs61 : LateInputs := ⟨(some ⟨(⟨743539494417148999623077,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨748446778164664329572595,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨373005438855515028853931,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨746010877711030149393313,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨483642440338759914676549,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨248917847099741656131887,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs61_valid : (wideInputs61).Valid 61 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan61 : ActiveValid 61 activeNodes61 := checkActive_sound wideInputs61_valid (by decide) (by decide +kernel)
def wideInputs62 : LateInputs := ⟨(some ⟨(⟨748446778164664328883887,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨188303190405864840932545,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨187711838602669568786229,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨750847354410678275147713,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨939149428368370005877379,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨967284880677519831188817,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs62_valid : (wideInputs62).Valid 62 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan62 : ActiveValid 62 activeNodes62 := checkActive_sound wideInputs62_valid (by decide) (by decide +kernel)
def wideInputs63 : LateInputs := ⟨(some ⟨(⟨753212761623433090797813,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨757838672787153177298285,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨377771575795713783086207,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨755543151591433601825519,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨911254193990192558984497,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨939149428368408402141253,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs63_valid : (wideInputs63).Valid 63 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan63 : ActiveValid 63 activeNodes63 := checkActive_sound wideInputs63_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
