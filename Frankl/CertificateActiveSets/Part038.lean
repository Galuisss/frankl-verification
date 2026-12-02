import Frankl.CertificateLateSubset
import Frankl.CertificateActiveNodes
import Frankl.CertificateActiveSets.Part036
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics.Box
def wideInputs152 : LateInputs := ⟨(some ⟨(⟨659163986687361599125369,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨666214753735715674592547,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨331355116023442801731637,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨331355116023443127445551,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-713441721052624741049851,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-1393504021305250176812761,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs152_valid : (wideInputs152).Valid 152 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan152 : ActiveValid 152 activeNodes152 := checkActive_sound wideInputs152_valid (by decide) (by decide +kernel)
def wideInputs153 : LateInputs := ⟨(some ⟨(⟨651945093143099627531481,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨164790996671849026669667,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨655575711576427328183775,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨20486740986763355105843,37778931862957161709568,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1460758614971862222066861,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-713441721052602187079757,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs153_valid : (wideInputs153).Valid 153 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan153 : ActiveValid 153 activeNodes153 := checkActive_sound wideInputs153_valid (by decide) (by decide +kernel)
def wideInputs154 : LateInputs := ⟨(some ⟨(⟨644555533152222276344921,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨162986273285775289674051,302231454903657293676544,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨648271810090947748060833,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨648271810090947881386457,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-1495154272694758733818143,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨-730379307485927791064561,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs154_valid : (wideInputs154).Valid 154 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan154 : ActiveValid 154 activeNodes154 := checkActive_sound wideInputs154_valid (by decide) (by decide +kernel)
def wideInputs155 : LateInputs := ⟨(some ⟨(⟨159248159783723786611359,302231454903657293676544,by decide,by decide⟩ : ℚ),(⟨644555533152222393684693,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨640795924831039320111707,1208925819614629174706176,by decide,by decide⟩ : ℚ),(⟨320397962415524387362417,604462909807314587353088,by decide,by decide⟩ : ℚ),by decide +kernel⟩),(some ⟨(⟨-765048378869100206777713,604462909807314587353088,by decide,by decide⟩ : ℚ),(⟨-1495154272694758212326559,1208925819614629174706176,by decide,by decide⟩ : ℚ),by decide +kernel⟩)⟩
theorem wideInputs155_valid : (wideInputs155).Valid 155 := checkLateInputs_sound (by decide +kernel)
theorem activeSpan155 : ActiveValid 155 activeNodes155 := checkActive_sound wideInputs155_valid (by decide) (by decide +kernel)
end Frankl.CertificateFeature
