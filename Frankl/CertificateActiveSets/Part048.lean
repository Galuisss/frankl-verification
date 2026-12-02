import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part046
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs192 : LateInputs := ⟨(some ⟨(⟨183411550918282294880387,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨12689501028063691893343,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨193326527348227736541377,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨193326527348228069063671,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1002435257039146855135887,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-3842031331632733474182771,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs192_valid : (wideInputs192).Valid 192 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan192 : ActiveValid 192 activeNodes192 := checkActive_sound wideInputs192_valid (by decide) (by decide +kernel)
def wideInputs193 : LateInputs := ⟨(some ⟨(⟨162893286103376712335085,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨183411550918283931008809,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨43318170272933504695901,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨173272681091740178463371,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2101172728835223117485061,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-4009741028156585464783675,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs193_valid : (wideInputs193).Valid 193 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan193 : ActiveValid 193 activeNodes193 := checkActive_sound wideInputs193_valid (by decide) (by decide +kernel)
def wideInputs194 : LateInputs := ⟨(some ⟨(⟨17666463551519188057273,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨81446643051688356729733,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨152253949773289813325757,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨19031743721661226750225,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2214487132878001433102325,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-262646591104402887345979,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs194_valid : (wideInputs194).Valid 194 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan194 : ActiveValid 194 activeNodes194 := checkActive_sound wideInputs194_valid (by decide) (by decide +kernel)
def wideInputs195 : LateInputs := ⟨(some ⟨(⟨29630503843997414906277,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨141331708412153521227895,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨130098980318307570231605,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨130098980318307745722509,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-4704922043686331261387059,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-553621783219500356059999,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs195_valid : (wideInputs195).Valid 195 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan195 : ActiveValid 195 activeNodes195 := checkActive_sound wideInputs195_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
