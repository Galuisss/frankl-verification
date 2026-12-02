import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part002
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs16 : LateInputs := ⟨(some ⟨(⟨84252872812196679978019,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨351573039841664843370183,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨344342182800698732670951,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨172171091400350120625247,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1436368776494305012655829,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨2952616391517169052612939,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs16_valid : (wideInputs16).Valid 16 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan16 : ActiveValid 16 activeNodes16 := checkActive_sound wideInputs16_valid (by decide) (by decide +kernel)
def wideInputs17 : LateInputs := ⟨(some ⟨(⟨351573039841664465495829,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨22859111609535535222285,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨358706734757535675551833,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨358706734757535702568523,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨174813312690545527765869,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨2872737552988611680918693,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs17_valid : (wideInputs17).Valid 17 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan17 : ActiveValid 17 activeNodes17 := checkActive_sound wideInputs17_valid (by decide) (by decide +kernel)
def wideInputs18 : LateInputs := ⟨(some ⟨(⟨182872892876284281425495,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨189774666782056860096069,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨93173142423377373666805,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨93173142423377374982951,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨2724988978093196886061193,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨349626625381091055629405,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs18_valid : (wideInputs18).Valid 18 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan18 : ActiveValid 18 activeNodes18 := checkActive_sound wideInputs18_valid (by decide) (by decide +kernel)
def wideInputs19 : LateInputs := ⟨(some ⟨(⟨189774666782052120164713,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨49125150006252189801193,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨193159102356517696551189,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨24144887794565041844113,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1328140761516797943048475,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨681247244523302444791109,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs19_valid : (wideInputs19).Valid 19 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan19 : ActiveValid 19 activeNodes19 := checkActive_sound wideInputs19_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
