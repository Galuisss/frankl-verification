import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part024
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs104 : LateInputs := ⟨(some ⟨(⟨836451735818124564099637,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨418498062323467219929611,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨836739072532036218422877,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨209184768133009407518785,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-30248369291467107126013,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-12095711997300513647565,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs104_valid : (wideInputs104).Valid 104 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan104 : ActiveValid 104 activeNodes104 := checkActive_sound wideInputs104_valid (by decide) (by decide +kernel)
def wideInputs105 : LateInputs := ⟨(some ⟨(⟨417893074686526899897103,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨209112933954531461864923,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨836134100083659316149101,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨418067050041829692728201,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-36311390166425665947113,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-120993477165865726701977,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs105_valid : (wideInputs105).Valid 105 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan105 : ActiveValid 105 activeNodes105 := checkActive_sound wideInputs105_valid (by decide) (by decide +kernel)
def wideInputs106 : LateInputs := ⟨(some ⟨(⟨834999231501421057618199,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨835786149373054733016575,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨52212991636990692908953,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨417703933095926539712939,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-169526871375579662910573,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-145245560665700902987193,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs106_valid : (wideInputs106).Valid 106 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan106 : ActiveValid 106 activeNodes106 := checkActive_sound wideInputs106_valid (by decide) (by decide +kernel)
def wideInputs107 : LateInputs := ⟨(some ⟨(⟨834090823682317049206385,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨834999231501421145212751,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨417280112356588265852099,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨1630000438892924101099,2361183241434822606848,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-96921184830660854171663,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-169526871375579479380801,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs107_valid : (wideInputs107).Valid 107 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan107 : ActiveValid 107 activeNodes107 := checkActive_sound wideInputs107_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
