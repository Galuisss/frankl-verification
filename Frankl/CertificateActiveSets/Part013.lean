import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part011
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs52 : LateInputs := ⟨(some ⟨(⟨346391651614467514507767,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨174756893899422002976131,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨173981238545442727721071,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨695924954181770911601297,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1233274399502703733128225,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨316124598216340078243567,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs52_valid : (wideInputs52).Valid 52 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan52 : ActiveValid 52 activeNodes52 := checkActive_sound wideInputs52_valid (by decide) (by decide +kernel)
def wideInputs53 : LateInputs := ⟨(some ⟨(⟨349513787798843772650561,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨352558335674972760109961,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨351045702093979746831045,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨702091404187983781202425,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨300606227965810902551671,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨1233274399502705493893605,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs53_valid : (wideInputs53).Valid 53 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan53 : ActiveValid 53 activeNodes53 := checkActive_sound wideInputs53_valid (by decide) (by decide +kernel)
def wideInputs54 : LateInputs := ⟨(some ⟨(⟨705116671349939509556941,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨88881552654331179258133,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨708103603305535643391831,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨354051801652768441071129,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨292983340783376530730615,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨601212455931625921997505,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs54_valid : (wideInputs54).Valid 54 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan54 : ActiveValid 54 activeNodes54 := checkActive_sound wideInputs54_valid (by decide) (by decide +kernel)
def wideInputs55 : LateInputs := ⟨(some ⟨(⟨177763105308662333036575,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨716836575288401484721943,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨713963341403528375487501,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨44622708837720523644375,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨285446006140619361810505,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨1171933363133506268075175,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs55_valid : (wideInputs55).Valid 55 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan55 : ActiveValid 55 activeNodes55 := checkActive_sound wideInputs55_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
