import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part043
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs180 : LateInputs := ⟨(some ⟨(⟨189774666782052120164713,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨49125150006252189801193,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨193159102356517696551189,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨24144887794565041844113,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-681247244523302444791109,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-1328140761516797943048475,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs180_valid : (wideInputs180).Valid 180 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan180 : ActiveValid 180 activeNodes180 := checkActive_sound wideInputs180_valid (by decide) (by decide +kernel)
def wideInputs181 : LateInputs := ⟨(some ⟨(⟨182872892876284281425495,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨189774666782056860096069,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨93173142423377373666805,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨93173142423377374982951,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-349626625381091055629405,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨-2724988978093196886061193,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs181_valid : (wideInputs181).Valid 181 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan181 : ActiveValid 181 activeNodes181 := checkActive_sound wideInputs181_valid (by decide) (by decide +kernel)
def wideInputs182 : LateInputs := ⟨(some ⟨(⟨351573039841664465495829,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨22859111609535535222285,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨358706734757535675551833,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨358706734757535702568523,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2872737552988611680918693,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-174813312690545527765869,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs182_valid : (wideInputs182).Valid 182 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan182 : ActiveValid 182 activeNodes182 := checkActive_sound wideInputs182_valid (by decide) (by decide +kernel)
def wideInputs183 : LateInputs := ⟨(some ⟨(⟨84252872812196679978019,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨351573039841664843370183,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨344342182800698732670951,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨172171091400350120625247,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2952616391517169052612939,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-1436368776494305012655829,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs183_valid : (wideInputs183).Valid 183 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan183 : ActiveValid 183 activeNodes183 := checkActive_sound wideInputs183_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
