import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs160 : LateInputs := ⟨(some ⟨(⟨596474729040667781538749,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨302474705006525294472671,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨586656158470209524143,1180591620717411303424,by decide,by decide⟩ : ℚ),(⟨600735906273494737181489,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1714066670976210174801847,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-837963523372001241053265,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs160_valid : (wideInputs160).Valid 160 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan160 : ActiveValid 160 activeNodes160 := checkActive_sound wideInputs160_valid (by decide) (by decide +kernel)
def wideInputs161 : LateInputs := ⟨(some ⟨(⟨587807496069207818122785,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨74559341130084224245951,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨592165417038773694099185,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨592165417038775877156593,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1752954739873147869587843,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-428516667744045162099211,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs161_valid : (wideInputs161).Valid 161 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan161 : ActiveValid 161 activeNodes161 := checkActive_sound wideInputs161_valid (by decide) (by decide +kernel)
def wideInputs162 : LateInputs := ⟨(some ⟨(⟨578943862783829211540723,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨587807496069217832994529,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨583400478509251450322131,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨583400478509251450325005,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-896317119658966070738567,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-109559671242070839847749,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs162_valid : (wideInputs162).Valid 162 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan162 : ActiveValid 162 activeNodes162 := checkActive_sound wideInputs162_valid (by decide) (by decide +kernel)
def wideInputs163 : LateInputs := ⟨(some ⟨(⟨71234969675361363617753,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨578943862783829222147341,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨574437132808687965033201,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨574437132808689477802497,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1833151631404901582402217,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-448158559829483021120129,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs163_valid : (wideInputs163).Valid 163 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan163 : ActiveValid 163 activeNodes163 := checkActive_sound wideInputs163_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
