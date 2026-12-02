import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part030
import Frankl.CertificateDerivativeCells.Part051
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode256_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3267_eq derivativeCell3267_sign

theorem derivativeRegion256 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode256_0_0

private theorem derivativeNode257_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3268_eq derivativeCell3268_sign

theorem derivativeRegion257 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode257_0_0

private theorem derivativeNode258_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3269_eq derivativeCell3269_sign

theorem derivativeRegion258 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode258_0_0

private theorem derivativeNode259_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3270_eq derivativeCell3270_sign

theorem derivativeRegion259 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode259_0_0

private theorem derivativeNode260_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3271_eq derivativeCell3271_sign

theorem derivativeRegion260 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode260_0_0

private theorem derivativeNode261_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3272_eq derivativeCell3272_sign

theorem derivativeRegion261 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode261_0_0

private theorem derivativeNode262_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3273_eq derivativeCell3273_sign

theorem derivativeRegion262 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode262_0_0

private theorem derivativeNode263_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3274_eq derivativeCell3274_sign

theorem derivativeRegion263 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode263_0_0

end Frankl.CertificateFeature
