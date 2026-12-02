import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part035
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs148 : LateInputs := ⟨(some ⟨(⟨21449435575865846964101,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨692783303228935101309519,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨172400595142477946679683,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨172400595142478347033661,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-648057181799824357383503,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-1264498392865360139958155,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs148_valid : (wideInputs148).Valid 148 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan148 : ActiveValid 148 activeNodes148 := checkActive_sound wideInputs148_valid (by decide) (by decide +kernel)
def wideInputs149 : LateInputs := ⟨(some ⟨(⟨84977684450800489189973,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨686381938427710654460067,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨683121723261854136613343,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨341560861630934842759433,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1328140761516798092161309,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-648057181799821973415373,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs149_valid : (wideInputs149).Valid 149 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan149 : ActiveValid 149 activeNodes149 := checkActive_sound wideInputs149_valid (by decide) (by decide +kernel)
def wideInputs150 : LateInputs := ⟨(some ⟨(⟨673099814316516365484193,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨339910737803201956761253,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨84560116237653868900289,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨10570014529706733643063,18889465931478580854784,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-85037318454449761590451,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨-664070380758399046077631,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs150_valid : (wideInputs150).Valid 150 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan150 : ActiveValid 150 activeNodes150 := checkActive_sound wideInputs150_valid (by decide) (by decide +kernel)
def wideInputs151 : LateInputs := ⟨(some ⟨(⟨666214753735713612302679,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨673099814316516634967281,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨334838925284925588079309,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨669677850569851452523935,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-696752010652626457980823,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-340149273817798782621679,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs151_valid : (wideInputs151).Valid 151 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan151 : ActiveValid 151 activeNodes151 := checkActive_sound wideInputs151_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
