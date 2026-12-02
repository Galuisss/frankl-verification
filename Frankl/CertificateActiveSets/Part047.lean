import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part045
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs188 : LateInputs := ⟨(some ⟨(⟨128739838724829079889893,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨274386898164944971284797,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨133001509696408701159209,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨266003019392817787982147,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-3438005798375699251954115,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-3326402083517833312327187,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs188_valid : (wideInputs188).Valid 188 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan188 : ActiveValid 188 activeNodes188 := checkActive_sound wideInputs188_valid (by decide) (by decide +kernel)
def wideInputs189 : LateInputs := ⟨(some ⟨(⟨239990203267905440732347,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨64369919362414558248751,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨248810914676399255229241,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨248810914676400032292411,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-3559608306194052228359079,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-859501449593924791883351,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs189_valid : (wideInputs189).Valid 189 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan189 : ActiveValid 189 activeNodes189 := checkActive_sound wideInputs189_valid (by decide) (by decide +kernel)
def wideInputs190 : LateInputs := ⟨(some ⟨(⟨55465860175612606689019,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨59997550816977001848185,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨28876294954437802702473,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨231010359635511685996565,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1846663717903906943663907,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-3559608306194049526102031,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs190_valid : (wideInputs190).Valid 190 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan190 : ActiveValid 190 activeNodes190 := checkActive_sound wideInputs190_valid (by decide) (by decide +kernel)
def wideInputs191 : LateInputs := ⟨(some ⟨(⟨50758004112253164453081,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨27732930087806303345209,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨106270308549968409782885,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨212540617099936879315509,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-3842031331632892925391311,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-3693327435807813887314475,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs191_valid : (wideInputs191).Valid 191 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan191 : ActiveValid 191 activeNodes191 := checkActive_sound wideInputs191_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
