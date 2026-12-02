import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part026
import Frankl.CertificateDerivativeCells.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode224_5_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3235_eq derivativeCell3235_sign

theorem derivativeRegion224 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode224_5_1

private theorem derivativeNode225_4_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3236_eq derivativeCell3236_sign

theorem derivativeRegion225 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode225_4_1

private theorem derivativeNode226_3_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3237_eq derivativeCell3237_sign

theorem derivativeRegion226 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode226_3_1

private theorem derivativeNode227_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3238_eq derivativeCell3238_sign

theorem derivativeRegion227 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode227_2_1

private theorem derivativeNode228_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3239_eq derivativeCell3239_sign

theorem derivativeRegion228 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode228_1_1

private theorem derivativeNode229_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3240_eq derivativeCell3240_sign

theorem derivativeRegion229 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode229_0_0

private theorem derivativeNode230_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3241_eq derivativeCell3241_sign

theorem derivativeRegion230 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode230_0_0

private theorem derivativeNode231_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3242_eq derivativeCell3242_sign

theorem derivativeRegion231 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode231_0_0

end Frankl.CertificateFeature
