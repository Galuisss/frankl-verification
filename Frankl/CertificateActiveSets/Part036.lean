import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part034
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs144 : LateInputs := ⟨(some ⟨(⟨177763105308662333036575,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨716836575288401484721943,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨713963341403528375487501,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨44622708837720523644375,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1171933363133506268075175,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-285446006140619361810505,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs144_valid : (wideInputs144).Valid 144 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan144 : ActiveValid 144 activeNodes144 := checkActive_sound wideInputs144_valid (by decide) (by decide +kernel)
def wideInputs145 : LateInputs := ⟨(some ⟨(⟨705116671349939509556941,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨88881552654331179258133,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨708103603305535643391831,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨354051801652768441071129,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-601212455931625921997505,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-292983340783376530730615,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs145_valid : (wideInputs145).Valid 145 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan145 : ActiveValid 145 activeNodes145 := checkActive_sound wideInputs145_valid (by decide) (by decide +kernel)
def wideInputs146 : LateInputs := ⟨(some ⟨(⟨349513787798843772650561,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨352558335674972760109961,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨351045702093979746831045,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨702091404187983781202425,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1233274399502705493893605,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-300606227965810902551671,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs146_valid : (wideInputs146).Valid 146 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan146 : ActiveValid 146 activeNodes146 := checkActive_sound wideInputs146_valid (by decide) (by decide +kernel)
def wideInputs147 : LateInputs := ⟨(some ⟨(⟨346391651614467514507767,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨174756893899422002976131,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨173981238545442727721071,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨695924954181770911601297,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-316124598216340078243567,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-1233274399502703733128225,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs147_valid : (wideInputs147).Valid 147 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan147 : ActiveValid 147 activeNodes147 := checkActive_sound wideInputs147_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
