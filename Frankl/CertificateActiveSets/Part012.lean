import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part010
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs48 : LateInputs := ⟨(some ⟨(⟨666214753735713612302679,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨673099814316516634967281,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨334838925284925588079309,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨669677850569851452523935,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨340149273817798782621679,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨696752010652626457980823,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs48_valid : (wideInputs48).Valid 48 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan48 : ActiveValid 48 activeNodes48 := checkActive_sound wideInputs48_valid (by decide) (by decide +kernel)
def wideInputs49 : LateInputs := ⟨(some ⟨(⟨673099814316516365484193,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨339910737803201956761253,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨84560116237653868900289,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨10570014529706733643063,18889465931478580854784,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨664070380758399046077631,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨85037318454449761590451,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs49_valid : (wideInputs49).Valid 49 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan49 : ActiveValid 49 activeNodes49 := checkActive_sound wideInputs49_valid (by decide) (by decide +kernel)
def wideInputs50 : LateInputs := ⟨(some ⟨(⟨84977684450800489189973,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨686381938427710654460067,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨683121723261854136613343,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨341560861630934842759433,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨648057181799821973415373,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨1328140761516798092161309,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs50_valid : (wideInputs50).Valid 50 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan50 : ActiveValid 50 activeNodes50 := checkActive_sound wideInputs50_valid (by decide) (by decide +kernel)
def wideInputs51 : LateInputs := ⟨(some ⟨(⟨21449435575865846964101,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨692783303228935101309519,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨172400595142477946679683,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨172400595142478347033661,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1264498392865360139958155,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨648057181799824357383503,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs51_valid : (wideInputs51).Valid 51 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan51 : ActiveValid 51 activeNodes51 := checkActive_sound wideInputs51_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
