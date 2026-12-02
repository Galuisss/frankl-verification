import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part026
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs112 : LateInputs := ⟨(some ⟨(⟨206929782616528645675983,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨829238245968198852830321,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨828494039725242171695285,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨414247019862621085849117,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-158054780352456006542551,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-145773518598653011037539,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs112_valid : (wideInputs112).Valid 112 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan112 : ActiveValid 112 activeNodes112 := checkActive_sound wideInputs112_valid (by decide) (by decide +kernel)
def wideInputs113 : LateInputs := ⟨(some ⟨(⟨826077041947547397225359,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨827719130466115278520401,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨25841046199083094743707,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨826913478370659131154161,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-340737135111372291371833,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-158054780352455206944261,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs113_valid : (wideInputs113).Valid 113 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan113 : ActiveValid 113 activeNodes113 := checkActive_sound wideInputs113_valid (by decide) (by decide +kernel)
def wideInputs114 : LateInputs := ⟨(some ⟨(⟨412155820858937286234553,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨826077041947548937207199,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨103151222252645177293257,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨206302444505290643398421,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-365435150782811037495285,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-340737135111369589648713,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs114_valid : (wideInputs114).Valid 114 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan114 : ActiveValid 114 activeNodes114 := checkActive_sound wideInputs114_valid (by decide) (by decide +kernel)
def wideInputs115 : LateInputs := ⟨(some ⟨(⟨51401410244348361772329,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨824311641717874645105069,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨823382586451740897606395,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨823382586451741951940161,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-390209087791405734697695,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-365435150782810899419455,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs115_valid : (wideInputs115).Valid 115 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan115 : ActiveValid 115 activeNodes115 := checkActive_sound wideInputs115_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
