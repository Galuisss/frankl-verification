import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part042
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs176 : LateInputs := ⟨(some ⟨(⟨215698369239444152172255,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨110896273952862789721819,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨437527352758421436635833,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨437527352758421546629301,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1233500571505393919912205,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-2408700269873018053308197,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs176_valid : (wideInputs176).Valid 176 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan176 : ActiveValid 176 activeNodes176 := checkActive_sound wideInputs176_valid (by decide) (by decide +kernel)
def wideInputs177 : LateInputs := ⟨(some ⟨(⟨209455668846715971494999,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨26962296154930617827023,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨425191878910050209311465,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨106297969727513535397785,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-631887723553163137123647,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-2467001143010780282799519,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs177_valid : (wideInputs177).Valid 177 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan177 : ActiveValid 177 activeNodes177 := checkActive_sound wideInputs177_valid (by decide) (by decide +kernel)
def wideInputs178 : LateInputs := ⟨(some ⟨(⟨203058563789819195413113,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨104727834423361431407817,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨206276805968248797383653,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨206276805968248797387521,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-323820356702926622573193,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨-1263775447106318527959877,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs178_valid : (wideInputs178).Valid 178 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan178 : ActiveValid 178 activeNodes178 := checkActive_sound wideInputs178_valid (by decide) (by decide +kernel)
def wideInputs179 : LateInputs := ⟨(some ⟨(⟨49125150006252131127809,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨406117127579638863563911,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨199800117160851766462957,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨49950029290212951030439,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2656281523033596408114897,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-161910178351463031100985,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs179_valid : (wideInputs179).Valid 179 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan179 : ActiveValid 179 activeNodes179 := checkActive_sound wideInputs179_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
