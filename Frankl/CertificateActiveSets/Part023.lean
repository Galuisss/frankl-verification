import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part021
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs92 : LateInputs := ⟨(some ⟨(⟨834090823682317049206385,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨834999231501421145212751,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨417280112356588265852099,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨1630000438892924101099,2361183241434822606848,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨169526871375579479380801,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨96921184830660854171663,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs92_valid : (wideInputs92).Valid 92 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan92 : ActiveValid 92 activeNodes92 := checkActive_sound wideInputs92_valid (by decide) (by decide +kernel)
def wideInputs93 : LateInputs := ⟨(some ⟨(⟨834999231501421057618199,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨835786149373054733016575,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨52212991636990692908953,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨417703933095926539712939,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨145245560665700902987193,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨169526871375579662910573,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs93_valid : (wideInputs93).Valid 93 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan93 : ActiveValid 93 activeNodes93 := checkActive_sound wideInputs93_valid (by decide) (by decide +kernel)
def wideInputs94 : LateInputs := ⟨(some ⟨(⟨417893074686526899897103,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨209112933954531461864923,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨836134100083659316149101,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨418067050041829692728201,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨120993477165865726701977,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨36311390166425665947113,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs94_valid : (wideInputs94).Valid 94 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan94 : ActiveValid 94 activeNodes94 := checkActive_sound wideInputs94_valid (by decide) (by decide +kernel)
def wideInputs95 : LateInputs := ⟨(some ⟨(⟨836451735818124564099637,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨418498062323467219929611,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨836739072532036218422877,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨209184768133009407518785,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨12095711997300513647565,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨30248369291467107126013,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs95_valid : (wideInputs95).Valid 95 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan95 : ActiveValid 95 activeNodes95 := checkActive_sound wideInputs95_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
