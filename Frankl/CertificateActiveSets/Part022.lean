import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part020
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs88 : LateInputs := ⟨(some ⟨(⟨829238245968198698342229,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨415317350202550615497085,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨414975893678259912311991,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨414975893678260117739913,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨267044256390895612085941,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨291547037197306299525913,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs88_valid : (wideInputs88).Valid 88 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan88 : ActiveValid 88 activeNodes88 := checkActive_sound wideInputs88_valid (by decide) (by decide +kernel)
def wideInputs89 : LateInputs := ⟨(some ⟨(⟨830634700405094340077125,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨831908779377338702444021,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨831287019993598302446437,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨207821754998399637215841,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨121297992492109256188625,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨267044256390911097292181,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs89_valid : (wideInputs89).Valid 89 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan89 : ActiveValid 89 activeNodes89 := checkActive_sound wideInputs89_valid (by decide) (by decide +kernel)
def wideInputs90 : LateInputs := ⟨(some ⟨(⟨831908779377338463723365,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨416530371245742599039183,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨832500010197609004640595,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨832500010197613616242029,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨54549264384724333207667,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨121297992492109520614929,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs90_valid : (wideInputs90).Valid 90 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan90 : ActiveValid 90 activeNodes90 := checkActive_sound wideInputs90_valid (by decide) (by decide +kernel)
def wideInputs91 : LateInputs := ⟨(some ⟨(⟨416530371245742404019239,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨417045411841160050094959,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨833591004701079304076169,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨208397751175269860847285,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨96921184830657537885583,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨54549264384724512157079,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs91_valid : (wideInputs91).Valid 91 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan91 : ActiveValid 91 activeNodes91 := checkActive_sound wideInputs91_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
