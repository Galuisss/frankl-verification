import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part039
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs164 : LateInputs := ⟨(some ⟨(⟨280305433167825999849413,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨569879757402891080236823,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨565271189668573899913365,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨4416181169285743974659,9444732965739290427392,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1874557247691496297735357,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-1833151631404901373501881,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs164_valid : (wideInputs164).Valid 164 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan164 : ActiveValid 164 activeNodes164 := checkActive_sound wideInputs164_valid (by decide) (by decide +kernel)
def wideInputs165 : LateInputs := ⟨(some ⟨(⟨551132613735108539303439,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨280305433167829014968033,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨277949103534477246351785,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨138974551767243980365217,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-958452869710321841248181,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-937278623845744484976649,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs165_valid : (wideInputs165).Valid 165 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan165 : ActiveValid 165 activeNodes165 := checkActive_sound wideInputs165_valid (by decide) (by decide +kernel)
def wideInputs166 : LateInputs := ⟨(some ⟨(⟨541440138636428186895583,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨551132613735108772194493,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨273156734813040757854177,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨546313469626091948726617,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1960256594923913380850375,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-1916905739420642312598081,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs166_valid : (wideInputs166).Valid 166 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan166 : ActiveValid 166 activeNodes166 := checkActive_sound wideInputs166_valid (by decide) (by decide +kernel)
def wideInputs167 : LateInputs := ⟨(some ⟨(⟨531528269315121126014945,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨8460002166194191740655,18889465931478580854784,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨268255982195180849168949,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨33531997774397651446239,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1002337368308004242784503,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-1960256594923913273730717,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs167_valid : (wideInputs167).Valid 167 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan167 : ActiveValid 167 activeNodes167 := checkActive_sound wideInputs167_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
