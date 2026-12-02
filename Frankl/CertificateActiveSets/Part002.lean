import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part000
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs8 : LateInputs := ⟨(some ⟨(⟨50758004112253164453081,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨27732930087806303345209,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨106270308549968409782885,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨212540617099936879315509,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨3693327435807813887314475,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨3842031331632892925391311,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs8_valid : (wideInputs8).Valid 8 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan8 : ActiveValid 8 activeNodes8 := checkActive_sound wideInputs8_valid (by decide) (by decide +kernel)
def wideInputs9 : LateInputs := ⟨(some ⟨(⟨55465860175612606689019,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨59997550816977001848185,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨28876294954437802702473,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨231010359635511685996565,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨3559608306194049526102031,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1846663717903906943663907,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs9_valid : (wideInputs9).Valid 9 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan9 : ActiveValid 9 activeNodes9 := checkActive_sound wideInputs9_valid (by decide) (by decide +kernel)
def wideInputs10 : LateInputs := ⟨(some ⟨(⟨239990203267905440732347,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨64369919362414558248751,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨248810914676399255229241,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨248810914676400032292411,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨859501449593924791883351,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨3559608306194052228359079,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs10_valid : (wideInputs10).Valid 10 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan10 : ActiveValid 10 activeNodes10 := checkActive_sound wideInputs10_valid (by decide) (by decide +kernel)
def wideInputs11 : LateInputs := ⟨(some ⟨(⟨128739838724829079889893,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨274386898164944971284797,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨133001509696408701159209,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨266003019392817787982147,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨3326402083517833312327187,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨3438005798375699251954115,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs11_valid : (wideInputs11).Valid 11 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan11 : ActiveValid 11 activeNodes11 := checkActive_sound wideInputs11_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
