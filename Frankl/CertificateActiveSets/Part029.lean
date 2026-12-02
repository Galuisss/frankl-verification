import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part027
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs116 : LateInputs := ⟨(some ⟨(⟨410204707507126536505287,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨25700705122174239694053,37778931862957161709568,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨821431524035396224850771,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨410715762017698148480093,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-51883065468236648392473,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨-390209087791401254151299,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs116_valid : (wideInputs116).Valid 116 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan116 : ActiveValid 116 activeNodes116 := checkActive_sound wideInputs116_valid (by decide) (by decide +kernel)
def wideInputs117 : LateInputs := ⟨(some ⟨(⟨204567943343679252011287,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨820409415014253786125015,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨102419522906922802475219,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨409678091627692716449759,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-110001785486141093488893,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-415064523745891968136715,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs117_valid : (wideInputs117).Valid 117 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan117 : ActiveValid 117 activeNodes117 := checkActive_sound wideInputs117_valid (by decide) (by decide +kernel)
def wideInputs118 : LateInputs := ⟨(some ⟨(⟨816009188635409705006949,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨51141985835919819403149,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨25536129005521793241037,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨408578064088348929819521,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-29065171242637473957071,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨-440007141944564136656361,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs118_valid : (wideInputs118).Valid 118 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan118 : ActiveValid 118 activeNodes118 := checkActive_sound wideInputs118_valid (by decide) (by decide +kernel)
def wideInputs119 : LateInputs := ⟨(some ⟨(⟨813621181149373088742441,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨204002297158853613946315,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨407415446937502634622019,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨814830893875005446210089,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-122544309536199268659095,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-232521369941093926500341,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs119_valid : (wideInputs119).Valid 119 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan119 : ActiveValid 119 activeNodes119 := checkActive_sound wideInputs119_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
