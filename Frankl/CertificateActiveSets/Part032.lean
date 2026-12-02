import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part030
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs128 : LateInputs := ⟨(some ⟨(⟨196597635242385072751271,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨197483531673036411260223,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨394089390727281677080137,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨394089390727284172673795,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-180472232502329338197615,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨-695572570454317687731859,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs128_valid : (wideInputs128).Valid 128 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan128 : ActiveValid 128 activeNodes128 := checkActive_sound wideInputs128_valid (by decide) (by decide +kernel)
def wideInputs129 : LateInputs := ⟨(some ⟨(⟨782714958751680003816677,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨786390540969540418240877,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨784569301976505104812557,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨784569301976505491117891,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-748372482396084917085669,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-721888930009317015258369,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs129_valid : (wideInputs129).Valid 129 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan129 : ActiveValid 129 activeNodes129 := checkActive_sound wideInputs129_valid (by decide) (by decide +kernel)
def wideInputs130 : LateInputs := ⟨(some ⟨(⟨389453262073342588700623,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨782714958751680012004753,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨195206850766705272050093,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨390413701533419349866899,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-775031243328166787499565,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-374186241198042446854195,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs130_valid : (wideInputs130).Valid 130 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan130 : ActiveValid 130 activeNodes130 := checkActive_sound wideInputs130_valid (by decide) (by decide +kernel)
def wideInputs131 : LateInputs := ⟨(some ⟨(⟨48435271281220710429181,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨389453262073375369902971,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨776952208625131901595747,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨388476104312572512965029,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-400936752714174208111773,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-6054931588500521031841,9444732965739290427392,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs131_valid : (wideInputs131).Valid 131 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan131 : ActiveValid 131 activeNodes131 := checkActive_sound wideInputs131_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
