import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part033
import Frankl.CertificateDerivativeCells.Part051
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode280_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨13,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3292_eq derivativeCell3292_sign

private theorem derivativeNode280_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨21,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3293_eq derivativeCell3293_sign

private theorem derivativeNode280_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨13,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode280_1_0 derivativeNode280_1_1

theorem derivativeRegion280 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨13,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode280_0_0

private theorem derivativeNode281_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨107,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3294_eq derivativeCell3294_sign

private theorem derivativeNode281_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨107,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3295_eq derivativeCell3295_sign

private theorem derivativeNode281_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode281_1_0 derivativeNode281_1_1

theorem derivativeRegion281 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨53,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode281_0_0

private theorem derivativeNode282_2_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨217,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3296_eq derivativeCell3296_sign

private theorem derivativeNode282_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨217,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨109,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3297_eq derivativeCell3297_sign

private theorem derivativeNode282_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨109,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode282_2_0 derivativeNode282_2_1

private theorem derivativeNode282_2_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨109,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨219,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3298_eq derivativeCell3298_sign

private theorem derivativeNode282_2_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨219,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3299_eq derivativeCell3299_sign

private theorem derivativeNode282_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨109,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode282_2_2 derivativeNode282_2_3

private theorem derivativeNode282_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode282_1_0 derivativeNode282_1_1

theorem derivativeRegion282 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨27,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode282_0_0

private theorem derivativeNode283_3_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨441,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3300_eq derivativeCell3300_sign

private theorem derivativeNode283_3_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨441,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3301_eq derivativeCell3301_sign

private theorem derivativeNode283_2_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode283_3_0 derivativeNode283_3_1

private theorem derivativeNode283_3_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨221,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨443,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3302_eq derivativeCell3302_sign

private theorem derivativeNode283_3_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨443,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨111,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3303_eq derivativeCell3303_sign

private theorem derivativeNode283_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨221,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨111,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode283_3_2 derivativeNode283_3_3

private theorem derivativeNode283_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨111,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode283_2_0 derivativeNode283_2_1

private theorem derivativeNode283_3_4 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨111,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨89,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3304_eq derivativeCell3304_sign

private theorem derivativeNode283_3_5 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨89,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨223,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3305_eq derivativeCell3305_sign

private theorem derivativeNode283_2_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨111,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨223,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode283_3_4 derivativeNode283_3_5

private theorem derivativeNode283_4_12 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨223,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨893,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3306_eq derivativeCell3306_sign

private theorem derivativeNode283_4_13 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨893,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨447,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3307_eq derivativeCell3307_sign

private theorem derivativeNode283_3_6 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨223,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨447,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode283_4_12 derivativeNode283_4_13

private theorem derivativeNode283_4_14 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨447,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨179,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3308_eq derivativeCell3308_sign

private theorem derivativeNode283_4_15 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨179,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3309_eq derivativeCell3309_sign

private theorem derivativeNode283_3_7 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨447,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode283_4_14 derivativeNode283_4_15

private theorem derivativeNode283_2_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨223,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode283_3_6 derivativeNode283_3_7

private theorem derivativeNode283_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨111,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode283_2_2 derivativeNode283_2_3

private theorem derivativeNode283_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode283_1_0 derivativeNode283_1_1

theorem derivativeRegion283 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨11,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode283_0_0

private theorem derivativeNode284_3_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨57,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨457,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3310_eq derivativeCell3310_sign

private theorem derivativeNode284_3_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨457,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨229,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3311_eq derivativeCell3311_sign

private theorem derivativeNode284_2_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨57,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨229,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode284_3_0 derivativeNode284_3_1

private theorem derivativeNode284_3_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨229,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨459,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3312_eq derivativeCell3312_sign

private theorem derivativeNode284_3_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨459,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,80,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3313_eq derivativeCell3313_sign

private theorem derivativeNode284_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨229,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,80,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode284_3_2 derivativeNode284_3_3

private theorem derivativeNode284_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨57,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,80,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode284_2_0 derivativeNode284_2_1

private theorem derivativeNode284_3_4 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨23,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨461,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3314_eq derivativeCell3314_sign

private theorem derivativeNode284_3_5 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨461,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨231,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3315_eq derivativeCell3315_sign

private theorem derivativeNode284_2_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨23,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨231,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode284_3_4 derivativeNode284_3_5

private theorem derivativeNode284_2_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨231,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3316_eq derivativeCell3316_sign

private theorem derivativeNode284_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨23,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode284_2_2 derivativeNode284_2_3

private theorem derivativeNode284_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨57,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode284_1_0 derivativeNode284_1_1

theorem derivativeRegion284 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨57,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode284_0_0

private theorem derivativeNode285_2_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨29,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨233,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3317_eq derivativeCell3317_sign

private theorem derivativeNode285_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨233,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨117,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3318_eq derivativeCell3318_sign

private theorem derivativeNode285_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨29,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨117,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode285_2_0 derivativeNode285_2_1

private theorem derivativeNode285_2_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨117,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3319_eq derivativeCell3319_sign

private theorem derivativeNode285_2_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨47,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3320_eq derivativeCell3320_sign

private theorem derivativeNode285_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨117,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode285_2_2 derivativeNode285_2_3

private theorem derivativeNode285_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨29,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode285_1_0 derivativeNode285_1_1

theorem derivativeRegion285 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨29,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode285_0_0

private theorem derivativeNode286_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨59,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨119,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3321_eq derivativeCell3321_sign

private theorem derivativeNode286_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨119,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,10,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3322_eq derivativeCell3322_sign

private theorem derivativeNode286_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨59,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,10,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode286_1_0 derivativeNode286_1_1

theorem derivativeRegion286 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨59,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,10,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode286_0_0

private theorem derivativeNode287_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨121,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3323_eq derivativeCell3323_sign

private theorem derivativeNode287_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨121,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3324_eq derivativeCell3324_sign

private theorem derivativeNode287_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode287_1_0 derivativeNode287_1_1

theorem derivativeRegion287 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode287_0_0

end Frankl.CertificateFeature
