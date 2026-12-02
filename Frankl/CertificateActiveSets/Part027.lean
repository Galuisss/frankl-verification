import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part025
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs108 : LateInputs := ⟨(some ⟨(⟨416530371245742404019239,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨417045411841160050094959,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨833591004701079304076169,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨208397751175269860847285,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-54549264384724512157079,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-96921184830657537885583,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs108_valid : (wideInputs108).Valid 108 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan108 : ActiveValid 108 activeNodes108 := checkActive_sound wideInputs108_valid (by decide) (by decide +kernel)
def wideInputs109 : LateInputs := ⟨(some ⟨(⟨831908779377338463723365,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨416530371245742599039183,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨832500010197609004640595,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨832500010197613616242029,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-121297992492109520614929,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-54549264384724333207667,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs109_valid : (wideInputs109).Valid 109 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan109 : ActiveValid 109 activeNodes109 := checkActive_sound wideInputs109_valid (by decide) (by decide +kernel)
def wideInputs110 : LateInputs := ⟨(some ⟨(⟨830634700405094340077125,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨831908779377338702444021,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨831287019993598302446437,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨207821754998399637215841,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-267044256390911097292181,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-121297992492109256188625,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs110_valid : (wideInputs110).Valid 110 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan110 : ActiveValid 110 activeNodes110 := checkActive_sound wideInputs110_valid (by decide) (by decide +kernel)
def wideInputs111 : LateInputs := ⟨(some ⟨(⟨829238245968198698342229,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨415317350202550615497085,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨414975893678259912311991,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨414975893678260117739913,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-291547037197306299525913,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-267044256390895612085941,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs111_valid : (wideInputs111).Valid 111 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan111 : ActiveValid 111 activeNodes111 := checkActive_sound wideInputs111_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
