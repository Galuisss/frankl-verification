import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs168 : LateInputs := ⟨(some ⟨(⟨16293484200948682877297,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨33220516832196899734819,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨526488353656290915462311,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨526488353656305156253891,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2050231212750054913475803,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-501168684153961147847021,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs168_valid : (wideInputs168).Valid 168 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan168 : ActiveValid 168 activeNodes168 := checkActive_sound wideInputs168_valid (by decide) (by decide +kernel)
def wideInputs169 : LateInputs := ⟨(some ⟨(⟨511023930434409715295339,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨260695747215178926155475,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨129059236077430907171503,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨516236944309723629767639,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2097004002589467611420961,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-64069725398439215998497,37778931862957161709568,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs169_valid : (wideInputs169).Valid 169 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan169 : ActiveValid 169 activeNodes169 := checkActive_sound wideInputs169_valid (by decide) (by decide +kernel)
def wideInputs170 : LateInputs := ⟨(some ⟨(⟨250209642312963958573565,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨511023930434409831810393,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨252875826572199385706029,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨126437913286099794069635,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-536269739519081820810027,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-262125500323683380610751,151115727451828646838272,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs170_valid : (wideInputs170).Valid 170 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan170 : ActiveValid 170 activeNodes170 := checkActive_sound wideInputs170_valid (by decide) (by decide +kernel)
def wideInputs171 : LateInputs := ⟨(some ⟨(⟨489570813094918489048805,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨250209642312965113569219,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨495025967464284093560191,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨247512983732146910538679,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-2194550910756358320529949,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-2145078958076324581374795,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs171_valid : (wideInputs171).Valid 171 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan171 : ActiveValid 171 activeNodes171 := checkActive_sound wideInputs171_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
