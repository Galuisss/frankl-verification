import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part048
import Frankl.CertificateDerivativeCells.Part054
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode400_4_4 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨2213,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3482_eq derivativeCell3482_sign

private theorem derivativeNode400_4_5 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨2213,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3483_eq derivativeCell3483_sign

private theorem derivativeNode400_3_2 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode400_4_4 derivativeNode400_4_5

private theorem derivativeNode400_3_3 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3484_eq derivativeCell3484_sign

private theorem derivativeNode400_2_1 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode400_3_2 derivativeNode400_3_3

theorem derivativeRegion400 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode400_2_1

private theorem derivativeNode401_2_2 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨111,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3485_eq derivativeCell3485_sign

private theorem derivativeNode401_2_3 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨111,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3486_eq derivativeCell3486_sign

private theorem derivativeNode401_1_1 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode401_2_2 derivativeNode401_2_3

theorem derivativeRegion401 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode401_1_1

end Frankl.CertificateFeature
