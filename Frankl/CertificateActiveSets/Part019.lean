import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part017
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs76 : LateInputs := ⟨(some ⟨(⟨802804268483186679276115,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨402849686311771078670163,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨402133907765485095233409,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨804267815530987444240781,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨283117693047180429889173,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨591827489534305094460135,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs76_valid : (wideInputs76).Valid 76 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan76 : ActiveValid 76 activeNodes76 := checkActive_sound wideInputs76_valid (by decide) (by decide +kernel)
def wideInputs77 : LateInputs := ⟨(some ⟨(⟨805699372623542026031843,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨808466829013045381816681,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨25221844321678071627531,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨403549509146849147102927,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨540767289822062736054485,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨566235386094361076044261,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs77_valid : (wideInputs77).Valid 77 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan77 : ActiveValid 77 activeNodes77 := checkActive_sound wideInputs77_valid (by decide) (by decide +kernel)
def wideInputs78 : LateInputs := ⟨(some ⟨(⟨404233414506517014704877,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨811107241339658271943929,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨404901439609385097194379,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨809802879218770397595953,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨128854172432138560636189,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨135191822455522961197201,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs78_valid : (wideInputs78).Valid 78 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan78 : ActiveValid 78 activeNodes78 := checkActive_sound wideInputs78_valid (by decide) (by decide +kernel)
def wideInputs79 : LateInputs := ⟨(some ⟨(⟨202776810334914487557115,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨813621181149373401845699,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨203094996455275080435733,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨101547498227638463816329,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨245088619072398276309821,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨128854172432138763274043,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs79_valid : (wideInputs79).Valid 79 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan79 : ActiveValid 79 activeNodes79 := checkActive_sound wideInputs79_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
