import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part007
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs36 : LateInputs := ⟨(some ⟨(⟨71234969675361363617753,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨578943862783829222147341,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨574437132808687965033201,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨574437132808689477802497,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨448158559829483021120129,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨1833151631404901582402217,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs36_valid : (wideInputs36).Valid 36 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan36 : ActiveValid 36 activeNodes36 := checkActive_sound wideInputs36_valid (by decide) (by decide +kernel)
def wideInputs37 : LateInputs := ⟨(some ⟨(⟨578943862783829211540723,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨587807496069217832994529,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨583400478509251450322131,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨583400478509251450325005,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨109559671242070839847749,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨896317119658966070738567,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs37_valid : (wideInputs37).Valid 37 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan37 : ActiveValid 37 activeNodes37 := checkActive_sound wideInputs37_valid (by decide) (by decide +kernel)
def wideInputs38 : LateInputs := ⟨(some ⟨(⟨587807496069207818122785,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨74559341130084224245951,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨592165417038773694099185,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨592165417038775877156593,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨428516667744045162099211,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨1752954739873147869587843,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs38_valid : (wideInputs38).Valid 38 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan38 : ActiveValid 38 activeNodes38 := checkActive_sound wideInputs38_valid (by decide) (by decide +kernel)
def wideInputs39 : LateInputs := ⟨(some ⟨(⟨596474729040667781538749,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨302474705006525294472671,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨586656158470209524143,1180591620717411303424,by decide,by decide⟩ : ℚ),(⟨600735906273494737181489,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨837963523372001241053265,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨1714066670976210174801847,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs39_valid : (wideInputs39).Valid 39 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan39 : ActiveValid 39 activeNodes39 := checkActive_sound wideInputs39_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
