import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part018
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs80 : LateInputs := ⟨(some ⟨(⟨813621181149373088742441,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨204002297158853613946315,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨407415446937502634622019,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨814830893875005446210089,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨232521369941093926500341,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨122544309536199268659095,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs80_valid : (wideInputs80).Valid 80 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan80 : ActiveValid 80 activeNodes80 := checkActive_sound wideInputs80_valid (by decide) (by decide +kernel)
def wideInputs81 : LateInputs := ⟨(some ⟨(⟨816009188635409705006949,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨51141985835919819403149,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨25536129005521793241037,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨408578064088348929819521,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨440007141944564136656361,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨29065171242637473957071,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs81_valid : (wideInputs81).Valid 81 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan81 : ActiveValid 81 activeNodes81 := checkActive_sound wideInputs81_valid (by decide) (by decide +kernel)
def wideInputs82 : LateInputs := ⟨(some ⟨(⟨204567943343679252011287,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨820409415014253786125015,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨102419522906922802475219,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨409678091627692716449759,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨415064523745891968136715,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨110001785486141093488893,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs82_valid : (wideInputs82).Valid 82 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan82 : ActiveValid 82 activeNodes82 := checkActive_sound wideInputs82_valid (by decide) (by decide +kernel)
def wideInputs83 : LateInputs := ⟨(some ⟨(⟨410204707507126536505287,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨25700705122174239694053,37778931862957161709568,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨821431524035396224850771,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨410715762017698148480093,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨390209087791401254151299,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨51883065468236648392473,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs83_valid : (wideInputs83).Valid 83 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan83 : ActiveValid 83 activeNodes83 := checkActive_sound wideInputs83_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
