import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part023
import Frankl.CertificateDerivativeCells.Part048
import Frankl.CertificateDerivativeCells.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode200_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨93,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3126_eq derivativeCell3126_sign

theorem derivativeRegion200 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨93,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode200_0_0

private theorem derivativeNode201_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨93,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨187,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3127_eq derivativeCell3127_sign

theorem derivativeRegion201 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨93,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨187,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode201_0_0

private theorem derivativeNode202_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨187,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3128_eq derivativeCell3128_sign

theorem derivativeRegion202 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨187,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode202_0_0

private theorem derivativeNode203_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3129_eq derivativeCell3129_sign

theorem derivativeRegion203 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode203_0_0

private theorem derivativeNode204_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨379,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3130_eq derivativeCell3130_sign

private theorem derivativeNode204_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨379,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3131_eq derivativeCell3131_sign

private theorem derivativeNode204_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode204_1_0 derivativeNode204_1_1

theorem derivativeRegion204 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode204_0_0

private theorem derivativeNode205_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨381,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3132_eq derivativeCell3132_sign

private theorem derivativeNode205_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨381,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3133_eq derivativeCell3133_sign

private theorem derivativeNode205_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode205_1_0 derivativeNode205_1_1

theorem derivativeRegion205 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode205_0_0

private theorem derivativeNode206_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨383,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3134_eq derivativeCell3134_sign

private theorem derivativeNode206_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨383,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨24,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3135_eq derivativeCell3135_sign

private theorem derivativeNode206_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨24,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode206_1_0 derivativeNode206_1_1

theorem derivativeRegion206 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨24,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode206_0_0

private theorem derivativeNode207_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨24,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨77,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3136_eq derivativeCell3136_sign

private theorem derivativeNode207_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨77,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨771,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3137_eq derivativeCell3137_sign

private theorem derivativeNode207_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨771,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨193,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3138_eq derivativeCell3138_sign

private theorem derivativeNode207_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨77,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨193,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode207_2_2 derivativeNode207_2_3

private theorem derivativeNode207_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨24,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨193,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode207_1_0 derivativeNode207_1_1

theorem derivativeRegion207 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨24,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨193,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode207_0_0

end Frankl.CertificateFeature
