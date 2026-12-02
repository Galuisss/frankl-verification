import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeCells.Part040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode16_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2581_eq derivativeCell2581_sign

private theorem derivativeNode16_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2582_eq derivativeCell2582_sign

private theorem derivativeNode16_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode16_2_0 derivativeNode16_2_1

private theorem derivativeNode16_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2583_eq derivativeCell2583_sign

private theorem derivativeNode16_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2584_eq derivativeCell2584_sign

private theorem derivativeNode16_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode16_2_2 derivativeNode16_2_3

private theorem derivativeNode16_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode16_1_0 derivativeNode16_1_1

theorem derivativeRegion16 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode16_0_0

private theorem derivativeNode17_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2585_eq derivativeCell2585_sign

private theorem derivativeNode17_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2586_eq derivativeCell2586_sign

private theorem derivativeNode17_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode17_2_0 derivativeNode17_2_1

private theorem derivativeNode17_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2587_eq derivativeCell2587_sign

private theorem derivativeNode17_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2588_eq derivativeCell2588_sign

private theorem derivativeNode17_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode17_2_2 derivativeNode17_2_3

private theorem derivativeNode17_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode17_1_0 derivativeNode17_1_1

theorem derivativeRegion17 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode17_0_0

private theorem derivativeNode18_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2589_eq derivativeCell2589_sign

private theorem derivativeNode18_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2590_eq derivativeCell2590_sign

private theorem derivativeNode18_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode18_2_0 derivativeNode18_2_1

private theorem derivativeNode18_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2591_eq derivativeCell2591_sign

private theorem derivativeNode18_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2592_eq derivativeCell2592_sign

private theorem derivativeNode18_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode18_2_2 derivativeNode18_2_3

private theorem derivativeNode18_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode18_1_0 derivativeNode18_1_1

theorem derivativeRegion18 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode18_0_0

private theorem derivativeNode19_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2593_eq derivativeCell2593_sign

private theorem derivativeNode19_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2594_eq derivativeCell2594_sign

private theorem derivativeNode19_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode19_2_0 derivativeNode19_2_1

private theorem derivativeNode19_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,16,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2595_eq derivativeCell2595_sign

private theorem derivativeNode19_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2596_eq derivativeCell2596_sign

private theorem derivativeNode19_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,16,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode19_2_2 derivativeNode19_2_3

private theorem derivativeNode19_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode19_1_0 derivativeNode19_1_1

theorem derivativeRegion19 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode19_0_0

private theorem derivativeNode20_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2597_eq derivativeCell2597_sign

private theorem derivativeNode20_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2598_eq derivativeCell2598_sign

private theorem derivativeNode20_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode20_2_0 derivativeNode20_2_1

private theorem derivativeNode20_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2599_eq derivativeCell2599_sign

private theorem derivativeNode20_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode20_1_0 derivativeNode20_1_1

theorem derivativeRegion20 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode20_0_0

private theorem derivativeNode21_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2600_eq derivativeCell2600_sign

private theorem derivativeNode21_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2601_eq derivativeCell2601_sign

private theorem derivativeNode21_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode21_1_0 derivativeNode21_1_1

theorem derivativeRegion21 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode21_0_0

private theorem derivativeNode22_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2602_eq derivativeCell2602_sign

private theorem derivativeNode22_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2603_eq derivativeCell2603_sign

private theorem derivativeNode22_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨2,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode22_1_0 derivativeNode22_1_1

theorem derivativeRegion22 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨2,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode22_0_0

private theorem derivativeNode23_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2604_eq derivativeCell2604_sign

private theorem derivativeNode23_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2605_eq derivativeCell2605_sign

private theorem derivativeNode23_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode23_1_0 derivativeNode23_1_1

theorem derivativeRegion23 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode23_0_0

end Frankl.CertificateFeature
