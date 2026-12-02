import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part016
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs72 : LateInputs := ⟨(some ⟨(⟨394967063346021810111133,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨396673266194086817755353,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨791656677519200629475129,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨24739271172475022129419,37778931862957161709568,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨669415647449908854834449,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨86946571306809637689101,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs72_valid : (wideInputs72).Valid 72 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan72 : ActiveValid 72 activeNodes72 := checkActive_sound wideInputs72_valid (by decide) (by decide +kernel)
def wideInputs73 : LateInputs := ⟨(some ⟨(⟨198336633097042657509545,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨796628536359487516543511,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨99375473425473078592825,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨795003787403785449868579,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨321705323886075494969423,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨669415647449917088841115,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs73_valid : (wideInputs73).Valid 73 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan73 : ActiveValid 73 activeNodes73 := checkActive_sound wideInputs73_valid (by decide) (by decide +kernel)
def wideInputs74 : LateInputs := ⟨(some ⟨(⟨796628536359487446951215,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨799780879917046580181593,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨798220870772373961815063,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨99777608846546967234175,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨308775142945727241295807,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨643410647772151123883947,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs74_valid : (wideInputs74).Valid 74 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan74 : ActiveValid 74 activeNodes74 := checkActive_sound wideInputs74_valid (by decide) (by decide +kernel)
def wideInputs75 : LateInputs := ⟨(some ⟨(⟨24993152497407705630585,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨100350533560398463359023,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨50081790678648189172609,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨801308650858371114812987,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨147956872383575597804939,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨617550285891454482597661,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs75_valid : (wideInputs75).Valid 75 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan75 : ActiveValid 75 activeNodes75 := checkActive_sound wideInputs75_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
