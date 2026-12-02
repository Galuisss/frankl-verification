import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part005
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs28 : LateInputs := ⟨(some ⟨(⟨489570813094918489048805,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨250209642312965113569219,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨495025967464284093560191,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨247512983732146910538679,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨2145078958076324581374795,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨2194550910756358320529949,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs28_valid : (wideInputs28).Valid 28 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan28 : ActiveValid 28 activeNodes28 := checkActive_sound wideInputs28_valid (by decide) (by decide +kernel)
def wideInputs29 : LateInputs := ⟨(some ⟨(⟨250209642312963958573565,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨511023930434409831810393,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨252875826572199385706029,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨126437913286099794069635,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨262125500323683380610751,151115727451828646838272,by decide,by decide⟩ : ℚ),(⟨536269739519081820810027,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs29_valid : (wideInputs29).Valid 29 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan29 : ActiveValid 29 activeNodes29 := checkActive_sound wideInputs29_valid (by decide) (by decide +kernel)
def wideInputs30 : LateInputs := ⟨(some ⟨(⟨511023930434409715295339,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨260695747215178926155475,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨129059236077430907171503,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨516236944309723629767639,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨64069725398439215998497,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨2097004002589467611420961,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs30_valid : (wideInputs30).Valid 30 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan30 : ActiveValid 30 activeNodes30 := checkActive_sound wideInputs30_valid (by decide) (by decide +kernel)
def wideInputs31 : LateInputs := ⟨(some ⟨(⟨16293484200948682877297,37778931862957161709568,by decide,by decide⟩ : ℚ),(⟨33220516832196899734819,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨526488353656290915462311,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨526488353656305156253891,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨501168684153961147847021,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨2050231212750054913475803,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs31_valid : (wideInputs31).Valid 31 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan31 : ActiveValid 31 activeNodes31 := checkActive_sound wideInputs31_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
