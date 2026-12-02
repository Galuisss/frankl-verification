import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part015
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs68 : LateInputs := ⟨(some ⟨(⟨48435271281220710429181,75557863725914323419136,by decide,by decide⟩ : ℚ),(⟨389453262073375369902971,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨776952208625131901595747,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨388476104312572512965029,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨6054931588500521031841,9444732965739290427392,by decide,by decide⟩ : ℚ),(⟨400936752714174208111773,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs68_valid : (wideInputs68).Valid 68 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan68 : ActiveValid 68 activeNodes68 := checkActive_sound wideInputs68_valid (by decide) (by decide +kernel)
def wideInputs69 : LateInputs := ⟨(some ⟨(⟨389453262073342588700623,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨782714958751680012004753,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨195206850766705272050093,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨390413701533419349866899,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨374186241198042446854195,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨775031243328166787499565,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs69_valid : (wideInputs69).Valid 69 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan69 : ActiveValid 69 activeNodes69 := checkActive_sound wideInputs69_valid (by decide) (by decide +kernel)
def wideInputs70 : LateInputs := ⟨(some ⟨(⟨782714958751680003816677,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨786390540969540418240877,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨784569301976505104812557,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨784569301976505491117891,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨721888930009317015258369,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨748372482396084917085669,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs70_valid : (wideInputs70).Valid 70 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan70 : ActiveValid 70 activeNodes70 := checkActive_sound wideInputs70_valid (by decide) (by decide +kernel)
def wideInputs71 : LateInputs := ⟨(some ⟨(⟨196597635242385072751271,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨197483531673036411260223,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨394089390727281677080137,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨394089390727284172673795,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨695572570454317687731859,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨180472232502329338197615,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs71_valid : (wideInputs71).Valid 71 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan71 : ActiveValid 71 activeNodes71 := checkActive_sound wideInputs71_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
