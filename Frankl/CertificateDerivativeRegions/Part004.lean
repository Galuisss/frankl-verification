import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part002
import Frankl.CertificateDerivativeCells.Part040
import Frankl.CertificateDerivativeCells.Part041
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode32_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,8,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2622_eq derivativeCell2622_sign

private theorem derivativeNode32_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2623_eq derivativeCell2623_sign

private theorem derivativeNode32_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,8,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode32_1_0 derivativeNode32_1_1

theorem derivativeRegion32 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,8,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode32_0_0

private theorem derivativeNode33_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2624_eq derivativeCell2624_sign

private theorem derivativeNode33_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2625_eq derivativeCell2625_sign

private theorem derivativeNode33_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode33_2_0 derivativeNode33_2_1

private theorem derivativeNode33_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨107,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2626_eq derivativeCell2626_sign

private theorem derivativeNode33_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨107,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2627_eq derivativeCell2627_sign

private theorem derivativeNode33_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode33_2_2 derivativeNode33_2_3

private theorem derivativeNode33_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode33_1_0 derivativeNode33_1_1

theorem derivativeRegion33 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode33_0_0

private theorem derivativeNode34_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨109,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2628_eq derivativeCell2628_sign

private theorem derivativeNode34_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨109,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2629_eq derivativeCell2629_sign

private theorem derivativeNode34_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode34_2_0 derivativeNode34_2_1

private theorem derivativeNode34_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨111,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2630_eq derivativeCell2630_sign

private theorem derivativeNode34_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨111,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2631_eq derivativeCell2631_sign

private theorem derivativeNode34_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode34_2_2 derivativeNode34_2_3

private theorem derivativeNode34_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode34_1_0 derivativeNode34_1_1

theorem derivativeRegion34 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode34_0_0

private theorem derivativeNode35_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨113,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2632_eq derivativeCell2632_sign

private theorem derivativeNode35_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨113,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨57,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2633_eq derivativeCell2633_sign

private theorem derivativeNode35_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨57,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode35_2_0 derivativeNode35_2_1

private theorem derivativeNode35_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨57,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2634_eq derivativeCell2634_sign

private theorem derivativeNode35_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2635_eq derivativeCell2635_sign

private theorem derivativeNode35_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨57,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode35_2_2 derivativeNode35_2_3

private theorem derivativeNode35_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode35_1_0 derivativeNode35_1_1

theorem derivativeRegion35 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode35_0_0

private theorem derivativeNode36_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨117,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2636_eq derivativeCell2636_sign

private theorem derivativeNode36_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨117,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2637_eq derivativeCell2637_sign

private theorem derivativeNode36_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode36_2_0 derivativeNode36_2_1

private theorem derivativeNode36_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨59,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨119,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2638_eq derivativeCell2638_sign

private theorem derivativeNode36_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨119,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2639_eq derivativeCell2639_sign

private theorem derivativeNode36_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨59,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode36_2_2 derivativeNode36_2_3

private theorem derivativeNode36_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode36_1_0 derivativeNode36_1_1

theorem derivativeRegion36 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode36_0_0

private theorem derivativeNode37_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨121,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2640_eq derivativeCell2640_sign

private theorem derivativeNode37_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨121,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2641_eq derivativeCell2641_sign

private theorem derivativeNode37_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode37_2_0 derivativeNode37_2_1

private theorem derivativeNode37_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨61,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨123,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2642_eq derivativeCell2642_sign

private theorem derivativeNode37_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨123,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2643_eq derivativeCell2643_sign

private theorem derivativeNode37_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨61,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode37_2_2 derivativeNode37_2_3

private theorem derivativeNode37_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode37_1_0 derivativeNode37_1_1

theorem derivativeRegion37 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode37_0_0

private theorem derivativeNode38_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨5,32,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2644_eq derivativeCell2644_sign

private theorem derivativeNode38_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨5,32,by decide,by decide⟩ : ℚ):ℝ) ((⟨63,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2645_eq derivativeCell2645_sign

private theorem derivativeNode38_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨63,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode38_2_0 derivativeNode38_2_1

private theorem derivativeNode38_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨63,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨127,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2646_eq derivativeCell2646_sign

private theorem derivativeNode38_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨127,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2647_eq derivativeCell2647_sign

private theorem derivativeNode38_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨63,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode38_2_2 derivativeNode38_2_3

private theorem derivativeNode38_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode38_1_0 derivativeNode38_1_1

theorem derivativeRegion38 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode38_0_0

private theorem derivativeNode39_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨129,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2648_eq derivativeCell2648_sign

private theorem derivativeNode39_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨129,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2649_eq derivativeCell2649_sign

private theorem derivativeNode39_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode39_2_0 derivativeNode39_2_1

private theorem derivativeNode39_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨131,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2650_eq derivativeCell2650_sign

private theorem derivativeNode39_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨131,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2651_eq derivativeCell2651_sign

private theorem derivativeNode39_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode39_2_2 derivativeNode39_2_3

private theorem derivativeNode39_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode39_1_0 derivativeNode39_1_1

theorem derivativeRegion39 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode39_0_0

end Frankl.CertificateFeature
