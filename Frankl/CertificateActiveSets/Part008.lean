import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part006
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs32 : LateInputs := ⟨(some ⟨(⟨531528269315121126014945,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨8460002166194191740655,18889465931478580854784,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨268255982195180849168949,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨33531997774397651446239,75557863725914323419136,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1960256594923913273730717,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1002337368308004242784503,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs32_valid : (wideInputs32).Valid 32 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan32 : ActiveValid 32 activeNodes32 := checkActive_sound wideInputs32_valid (by decide) (by decide +kernel)
def wideInputs33 : LateInputs := ⟨(some ⟨(⟨541440138636428186895583,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨551132613735108772194493,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨273156734813040757854177,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨546313469626091948726617,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1916905739420642312598081,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1960256594923913380850375,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs33_valid : (wideInputs33).Valid 33 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan33 : ActiveValid 33 activeNodes33 := checkActive_sound wideInputs33_valid (by decide) (by decide +kernel)
def wideInputs34 : LateInputs := ⟨(some ⟨(⟨551132613735108539303439,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨280305433167829014968033,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨277949103534477246351785,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨138974551767243980365217,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨937278623845744484976649,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨958452869710321841248181,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs34_valid : (wideInputs34).Valid 34 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan34 : ActiveValid 34 activeNodes34 := checkActive_sound wideInputs34_valid (by decide) (by decide +kernel)
def wideInputs35 : LateInputs := ⟨(some ⟨(⟨280305433167825999849413,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨569879757402891080236823,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨565271189668573899913365,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨4416181169285743974659,9444732965739290427392,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨1833151631404901373501881,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨1874557247691496297735357,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs35_valid : (wideInputs35).Valid 35 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan35 : ActiveValid 35 activeNodes35 := checkActive_sound wideInputs35_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
