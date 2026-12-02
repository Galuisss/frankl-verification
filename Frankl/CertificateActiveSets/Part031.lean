import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part029
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs124 : LateInputs := ⟨(some ⟨(⟨24993152497407705630585,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨100350533560398463359023,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨50081790678648189172609,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨801308650858371114812987,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-617550285891454482597661,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-147956872383575597804939,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs124_valid : (wideInputs124).Valid 124 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan124 : ActiveValid 124 activeNodes124 := checkActive_sound wideInputs124_valid (by decide) (by decide +kernel)
def wideInputs125 : LateInputs := ⟨(some ⟨(⟨796628536359487446951215,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨799780879917046580181593,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨798220870772373961815063,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨99777608846546967234175,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-643410647772151123883947,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-308775142945727241295807,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs125_valid : (wideInputs125).Valid 125 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan125 : ActiveValid 125 activeNodes125 := checkActive_sound wideInputs125_valid (by decide) (by decide +kernel)
def wideInputs126 : LateInputs := ⟨(some ⟨(⟨198336633097042657509545,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨796628536359487516543511,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨99375473425473078592825,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨795003787403785449868579,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-669415647449917088841115,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-321705323886075494969423,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs126_valid : (wideInputs126).Valid 126 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan126 : ActiveValid 126 activeNodes126 := checkActive_sound wideInputs126_valid (by decide) (by decide +kernel)
def wideInputs127 : LateInputs := ⟨(some ⟨(⟨394967063346021810111133,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨396673266194086817755353,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨791656677519200629475129,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨24739271172475022129419,37778931862957161709568,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-86946571306809637689101,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨-669415647449908854834449,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs127_valid : (wideInputs127).Valid 127 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan127 : ActiveValid 127 activeNodes127 := checkActive_sound wideInputs127_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
