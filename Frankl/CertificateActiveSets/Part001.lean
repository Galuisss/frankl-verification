import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs4 : LateInputs := ⟨(some ⟨(⟨29630503843997414906277,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨141331708412153521227895,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨130098980318307570231605,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨130098980318307745722509,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨553621783219500356059999,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨4704922043686331261387059,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs4_valid : (wideInputs4).Valid 4 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan4 : ActiveValid 4 activeNodes4 := checkActive_sound wideInputs4_valid (by decide) (by decide +kernel)
def wideInputs5 : LateInputs := ⟨(some ⟨(⟨17666463551519188057273,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨81446643051688356729733,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨152253949773289813325757,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨19031743721661226750225,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨262646591104402887345979,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨2214487132878001433102325,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs5_valid : (wideInputs5).Valid 5 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan5 : ActiveValid 5 activeNodes5 := checkActive_sound wideInputs5_valid (by decide) (by decide +kernel)
def wideInputs6 : LateInputs := ⟨(some ⟨(⟨162893286103376712335085,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨183411550918283931008809,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨43318170272933504695901,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨173272681091740178463371,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨4009741028156585464783675,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨2101172728835223117485061,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs6_valid : (wideInputs6).Valid 6 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan6 : ActiveValid 6 activeNodes6 := checkActive_sound wideInputs6_valid (by decide) (by decide +kernel)
def wideInputs7 : LateInputs := ⟨(some ⟨(⟨183411550918282294880387,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨12689501028063691893343,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨193326527348227736541377,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨193326527348228069063671,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨3842031331632733474182771,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1002435257039146855135887,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs7_valid : (wideInputs7).Valid 7 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan7 : ActiveValid 7 activeNodes7 := checkActive_sound wideInputs7_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
