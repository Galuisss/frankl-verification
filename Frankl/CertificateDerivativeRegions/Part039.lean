import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part037
import Frankl.CertificateDerivativeCells.Part052
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode312_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨289,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3363_eq derivativeCell3363_sign

private theorem derivativeNode312_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨289,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3364_eq derivativeCell3364_sign

private theorem derivativeNode312_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode312_1_0 derivativeNode312_1_1

theorem derivativeRegion312 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode312_0_0

private theorem derivativeNode313_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨29,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨73,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3365_eq derivativeCell3365_sign

theorem derivativeRegion313 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨29,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨73,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode313_0_0

private theorem derivativeNode314_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨73,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨147,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3366_eq derivativeCell3366_sign

theorem derivativeRegion314 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨73,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨147,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode314_0_0

private theorem derivativeNode315_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨147,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3367_eq derivativeCell3367_sign

theorem derivativeRegion315 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨147,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode315_0_0

private theorem derivativeNode316_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨37,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨149,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3368_eq derivativeCell3368_sign

theorem derivativeRegion316 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨37,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨149,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode316_0_0

private theorem derivativeNode317_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨149,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,4,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3369_eq derivativeCell3369_sign

theorem derivativeRegion317 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨149,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,4,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode317_0_0

private theorem derivativeNode318_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3,4,by decide,by decide⟩ : ℚ):ℝ) ((⟨151,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3370_eq derivativeCell3370_sign

theorem derivativeRegion318 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3,4,by decide,by decide⟩ : ℚ):ℝ) ((⟨151,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode318_0_0

private theorem derivativeNode319_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨151,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3371_eq derivativeCell3371_sign

theorem derivativeRegion319 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨151,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode319_0_0

end Frankl.CertificateFeature
