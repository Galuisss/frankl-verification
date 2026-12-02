import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs196 : LateInputs := ⟨(some ⟨(⟨94154176523453728364719,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨59261007687996930294147,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨53279280546673132019021,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨106558561093350368372929,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-632357579554854958600723,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨-4704922043686170814249667,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs196_valid : (wideInputs196).Valid 196 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan196 : ActiveValid 196 activeNodes196 := checkActive_sound wideInputs196_valid (by decide) (by decide +kernel)
def wideInputs197 : LateInputs := ⟨(some ⟨(⟨67701700819609948186777,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨47077088261726864463713,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨81236043668020722882949,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨81236043668020723010787,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2777579515525751102553687,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-1264715159109709907842585,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs197_valid : (wideInputs197).Valid 197 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan197 : ActiveValid 197 activeNodes197 := checkActive_sound wideInputs197_valid (by decide) (by decide +kernel)
def wideInputs198 : LateInputs := ⟨(some ⟨(⟨38055855600880912660107,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨67701700819611549619527,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨26698036493271398931673,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨26698036493271446614567,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-3199606436850109676870713,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-5555159031051342783954801,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs198_valid : (wideInputs198).Valid 198 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan198 : ActiveValid 198 activeNodes198 := checkActive_sound wideInputs198_valid (by decide) (by decide +kernel)
def wideInputs199 : LateInputs := ⟨(some ⟨(⟨0,1,by decide,by decide⟩ : ℚ),(⟨38055855600882327606123,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨21126623974424686589625,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨21126623974427780089281,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),none⟩
theorem wideInputs199_valid : (wideInputs199).Valid 199 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan199 : ActiveValid 199 activeNodes199 := checkActive_sound wideInputs199_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
