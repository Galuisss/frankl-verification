import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part005
import Frankl.CertificateDerivativeCells.Part044
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode56_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨99,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2826_eq derivativeCell2826_sign

private theorem derivativeNode56_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨99,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,4,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2827_eq derivativeCell2827_sign

private theorem derivativeNode56_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,4,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode56_1_0 derivativeNode56_1_1

theorem derivativeRegion56 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,4,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode56_0_0

private theorem derivativeNode57_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,4,by decide,by decide⟩ : ℚ):ℝ) ((⟨101,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2828_eq derivativeCell2828_sign

private theorem derivativeNode57_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨101,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2829_eq derivativeCell2829_sign

private theorem derivativeNode57_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,4,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode57_1_0 derivativeNode57_1_1

theorem derivativeRegion57 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,4,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode57_0_0

private theorem derivativeNode58_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨103,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2830_eq derivativeCell2830_sign

private theorem derivativeNode58_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨103,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,50,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2831_eq derivativeCell2831_sign

private theorem derivativeNode58_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,50,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode58_1_0 derivativeNode58_1_1

theorem derivativeRegion58 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,50,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode58_0_0

private theorem derivativeNode59_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2832_eq derivativeCell2832_sign

theorem derivativeRegion59 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode59_0_0

private theorem derivativeNode60_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2833_eq derivativeCell2833_sign

theorem derivativeRegion60 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode60_0_0

private theorem derivativeNode61_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2834_eq derivativeCell2834_sign

theorem derivativeRegion61 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode61_0_0

private theorem derivativeNode62_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2835_eq derivativeCell2835_sign

theorem derivativeRegion62 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode62_0_0

private theorem derivativeNode63_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨57,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2836_eq derivativeCell2836_sign

theorem derivativeRegion63 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨57,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode63_0_0

end Frankl.CertificateFeature
