import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part023
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs100 : LateInputs := ⟨(some ⟨(⟨837903076073541946637509,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨693147180561,1000000000000,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨209487102934072602332929,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨209487102934072679932377,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-24179322391199640945371,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨2419,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs100_valid : (wideInputs100).Valid 100 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan100 : ActiveValid 100 activeNodes100 := checkActive_sound wideInputs100_valid (by decide) (by decide +kernel)
def wideInputs101 : LateInputs := ⟨(some ⟨(⟨837721722086487575522683,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨418951538036771067264547,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨837827514116678392210203,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨837827514116681501302083,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-48363481936824344081255,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-12089661195599634368445,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs101_valid : (wideInputs101).Valid 101 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan101 : ActiveValid 101 activeNodes101 := checkActive_sound wideInputs101_valid (by decide) (by decide +kernel)
def wideInputs102 : LateInputs := ⟨(some ⟨(⟨837419425121289861785767,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨104715215260811010298833,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨418792847345238018733369,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨837585694690476152904705,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-4534832599996930333033,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨-48363481936823309698713,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs102_valid : (wideInputs102).Valid 102 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan102 : ActiveValid 102 activeNodes102 := checkActive_sound wideInputs102_valid (by decide) (by decide +kernel)
def wideInputs103 : LateInputs := ⟨(some ⟨(⟨418498062323467180755775,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨837419425121291969257005,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨418611452527334192155151,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨418611452527334598906071,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-96765695978404262728209,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-4534832599996674571951,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs103_valid : (wideInputs103).Valid 103 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan103 : ActiveValid 103 activeNodes103 := checkActive_sound wideInputs103_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
