import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part001
import Frankl.CertificateDerivativeCells.Part040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode24_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2606_eq derivativeCell2606_sign

private theorem derivativeNode24_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2607_eq derivativeCell2607_sign

private theorem derivativeNode24_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode24_1_0 derivativeNode24_1_1

theorem derivativeRegion24 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode24_0_0

private theorem derivativeNode25_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2608_eq derivativeCell2608_sign

private theorem derivativeNode25_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2609_eq derivativeCell2609_sign

private theorem derivativeNode25_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode25_1_0 derivativeNode25_1_1

theorem derivativeRegion25 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode25_0_0

private theorem derivativeNode26_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2610_eq derivativeCell2610_sign

private theorem derivativeNode26_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2611_eq derivativeCell2611_sign

private theorem derivativeNode26_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode26_1_0 derivativeNode26_1_1

theorem derivativeRegion26 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode26_0_0

private theorem derivativeNode27_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2612_eq derivativeCell2612_sign

private theorem derivativeNode27_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2613_eq derivativeCell2613_sign

private theorem derivativeNode27_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode27_1_0 derivativeNode27_1_1

theorem derivativeRegion27 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode27_0_0

private theorem derivativeNode28_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2614_eq derivativeCell2614_sign

private theorem derivativeNode28_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2615_eq derivativeCell2615_sign

private theorem derivativeNode28_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode28_1_0 derivativeNode28_1_1

theorem derivativeRegion28 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode28_0_0

private theorem derivativeNode29_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2616_eq derivativeCell2616_sign

private theorem derivativeNode29_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2617_eq derivativeCell2617_sign

private theorem derivativeNode29_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode29_1_0 derivativeNode29_1_1

theorem derivativeRegion29 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode29_0_0

private theorem derivativeNode30_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2618_eq derivativeCell2618_sign

private theorem derivativeNode30_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2619_eq derivativeCell2619_sign

private theorem derivativeNode30_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode30_1_0 derivativeNode30_1_1

theorem derivativeRegion30 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode30_0_0

private theorem derivativeNode31_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2620_eq derivativeCell2620_sign

private theorem derivativeNode31_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,8,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2621_eq derivativeCell2621_sign

private theorem derivativeNode31_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,8,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode31_1_0 derivativeNode31_1_1

theorem derivativeRegion31 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,8,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode31_0_0

end Frankl.CertificateFeature
