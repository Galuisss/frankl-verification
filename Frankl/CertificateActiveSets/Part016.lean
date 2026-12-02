import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part014
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs64 : LateInputs := ⟨(some ⟨(⟨189459668196775308342189,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨381162843287499306850927,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨760099470434625345010223,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨760099470434625424918721,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨883588780311189509090971,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨911254193990353342645651,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs64_valid : (wideInputs64).Valid 64 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan64 : ActiveValid 64 activeNodes64 := checkActive_sound wideInputs64_valid (by decide) (by decide +kernel)
def wideInputs65 : LateInputs := ⟨(some ⟨(⟨762325686574998612511823,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨766674926960489371566803,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨382258730064720812561957,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨764517460129474406272971,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨856143201590157079546951,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨883588780311189510865023,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs65_valid : (wideInputs65).Valid 65 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan65 : ActiveValid 65 activeNodes65 := checkActive_sound wideInputs65_valid (by decide) (by decide +kernel)
def wideInputs66 : LateInputs := ⟨(some ⟨(⟨95834365870055956406639,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨770887468960993246545501,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨192199554982712658192701,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨384399109965430933732841,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨828907856912337024217483,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨856143201590219352411761,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs66_valid : (wideInputs66).Valid 66 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan66 : ActiveValid 66 activeNodes66 := checkActive_sound wideInputs66_valid (by decide) (by decide +kernel)
def wideInputs67 : LateInputs := ⟨(some ⟨(⟨96360933620121323870101,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨193741085124882959372719,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨772942801084028566802345,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨193235700271007184863797,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨400936752714173519485261,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨414453928456200995716593,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs67_valid : (wideInputs67).Valid 67 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan67 : ActiveValid 67 activeNodes67 := checkActive_sound wideInputs67_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
