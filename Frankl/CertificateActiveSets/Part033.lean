import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part031
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs132 : LateInputs := ⟨(some ⟨(⟨96360933620121323870101,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨193741085124882959372719,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨772942801084028566802345,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨193235700271007184863797,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-414453928456200995716593,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-400936752714173519485261,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs132_valid : (wideInputs132).Valid 132 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan132 : ActiveValid 132 activeNodes132 := checkActive_sound wideInputs132_valid (by decide) (by decide +kernel)
def wideInputs133 : LateInputs := ⟨(some ⟨(⟨95834365870055956406639,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨770887468960993246545501,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨192199554982712658192701,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨384399109965430933732841,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-856143201590219352411761,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-828907856912337024217483,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs133_valid : (wideInputs133).Valid 133 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan133 : ActiveValid 133 activeNodes133 := checkActive_sound wideInputs133_valid (by decide) (by decide +kernel)
def wideInputs134 : LateInputs := ⟨(some ⟨(⟨762325686574998612511823,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨766674926960489371566803,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨382258730064720812561957,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨764517460129474406272971,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-883588780311189510865023,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-856143201590157079546951,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs134_valid : (wideInputs134).Valid 134 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan134 : ActiveValid 134 activeNodes134 := checkActive_sound wideInputs134_valid (by decide) (by decide +kernel)
def wideInputs135 : LateInputs := ⟨(some ⟨(⟨189459668196775308342189,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨381162843287499306850927,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨760099470434625345010223,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨760099470434625424918721,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-911254193990353342645651,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-883588780311189509090971,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs135_valid : (wideInputs135).Valid 135 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan135 : ActiveValid 135 activeNodes135 := checkActive_sound wideInputs135_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
