import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part003
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs20 : LateInputs := ⟨(some ⟨(⟨49125150006252131127809,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨406117127579638863563911,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨199800117160851766462957,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨49950029290212951030439,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨161910178351463031100985,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨2656281523033596408114897,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs20_valid : (wideInputs20).Valid 20 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan20 : ActiveValid 20 activeNodes20 := checkActive_sound wideInputs20_valid (by decide) (by decide +kernel)
def wideInputs21 : LateInputs := ⟨(some ⟨(⟨203058563789819195413113,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨104727834423361431407817,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨206276805968248797383653,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨206276805968248797387521,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1263775447106318527959877,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨323820356702926622573193,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs21_valid : (wideInputs21).Valid 21 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan21 : ActiveValid 21 activeNodes21 := checkActive_sound wideInputs21_valid (by decide) (by decide +kernel)
def wideInputs22 : LateInputs := ⟨(some ⟨(⟨209455668846715971494999,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨26962296154930617827023,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨425191878910050209311465,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨106297969727513535397785,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨2467001143010780282799519,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨631887723553163137123647,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs22_valid : (wideInputs22).Valid 22 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan22 : ActiveValid 22 activeNodes22 := checkActive_sound wideInputs22_valid (by decide) (by decide +kernel)
def wideInputs23 : LateInputs := ⟨(some ⟨(⟨215698369239444152172255,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨110896273952862789721819,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨437527352758421436635833,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨437527352758421546629301,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨2408700269873018053308197,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1233500571505393919912205,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs23_valid : (wideInputs23).Valid 23 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan23 : ActiveValid 23 activeNodes23 := checkActive_sound wideInputs23_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
