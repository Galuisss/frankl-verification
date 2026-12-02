import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs120 : LateInputs := ⟨(some ⟨(⟨202776810334914487557115,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨813621181149373401845699,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨203094996455275080435733,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨101547498227638463816329,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-128854172432138763274043,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-245088619072398276309821,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs120_valid : (wideInputs120).Valid 120 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan120 : ActiveValid 120 activeNodes120 := checkActive_sound wideInputs120_valid (by decide) (by decide +kernel)
def wideInputs121 : LateInputs := ⟨(some ⟨(⟨404233414506517014704877,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨811107241339658271943929,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨404901439609385097194379,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨809802879218770397595953,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-135191822455522961197201,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-128854172432138560636189,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs121_valid : (wideInputs121).Valid 121 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan121 : ActiveValid 121 activeNodes121 := checkActive_sound wideInputs121_valid (by decide) (by decide +kernel)
def wideInputs122 : LateInputs := ⟨(some ⟨(⟨805699372623542026031843,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨808466829013045381816681,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨25221844321678071627531,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨403549509146849147102927,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-566235386094361076044261,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-540767289822062736054485,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs122_valid : (wideInputs122).Valid 122 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan122 : ActiveValid 122 activeNodes122 := checkActive_sound wideInputs122_valid (by decide) (by decide +kernel)
def wideInputs123 : LateInputs := ⟨(some ⟨(⟨802804268483186679276115,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨402849686311771078670163,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨402133907765485095233409,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨804267815530987444240781,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-591827489534305094460135,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-283117693047180429889173,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs123_valid : (wideInputs123).Valid 123 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan123 : ActiveValid 123 activeNodes123 := checkActive_sound wideInputs123_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
