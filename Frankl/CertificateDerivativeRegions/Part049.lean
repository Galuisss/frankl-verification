import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part047
import Frankl.CertificateDerivativeCells.Part054
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode392_1_0 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨137,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3456_eq derivativeCell3456_sign

private theorem derivativeNode392_2_2 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) ((⟨551,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3457_eq derivativeCell3457_sign

private theorem derivativeNode392_3_6 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨551,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1103,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3458_eq derivativeCell3458_sign

private theorem derivativeNode392_3_7 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨1103,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3459_eq derivativeCell3459_sign

private theorem derivativeNode392_2_3 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨551,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode392_3_6 derivativeNode392_3_7

private theorem derivativeNode392_1_1 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode392_2_2 derivativeNode392_2_3

private theorem derivativeNode392_0_0 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨137,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode392_1_0 derivativeNode392_1_1

theorem derivativeRegion392 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨137,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode392_0_0

private theorem derivativeNode393_4_0 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨2209,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3460_eq derivativeCell3460_sign

private theorem derivativeNode393_4_1 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨2209,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3461_eq derivativeCell3461_sign

private theorem derivativeNode393_3_0 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode393_4_0 derivativeNode393_4_1

theorem derivativeRegion393 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode393_3_0

private theorem derivativeNode394_6_8 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨8841,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3462_eq derivativeCell3462_sign

private theorem derivativeNode394_6_9 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨8841,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3463_eq derivativeCell3463_sign

private theorem derivativeNode394_5_4 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode394_6_8 derivativeNode394_6_9

theorem derivativeRegion394 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode394_5_4

private theorem derivativeNode395_7_20 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3537,5120,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3464_eq derivativeCell3464_sign

private theorem derivativeNode395_7_21 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨3537,5120,by decide,by decide⟩ : ℚ):ℝ) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3465_eq derivativeCell3465_sign

private theorem derivativeNode395_6_10 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode395_7_20 derivativeNode395_7_21

theorem derivativeRegion395 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode395_6_10

private theorem derivativeNode396_8_44 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3466_eq derivativeCell3466_sign

private theorem derivativeNode396_9_90 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨70747,102400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3467_eq derivativeCell3467_sign

private theorem derivativeNode396_9_91 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨70747,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3468_eq derivativeCell3468_sign

private theorem derivativeNode396_8_45 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode396_9_90 derivativeNode396_9_91

private theorem derivativeNode396_7_22 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode396_8_44 derivativeNode396_8_45

theorem derivativeRegion396 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode396_7_22

private theorem derivativeNode397_14_2976 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2263969,3276800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3469_eq derivativeCell3469_sign

private theorem derivativeNode397_14_2977 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨2263969,3276800,by decide,by decide⟩ : ℚ):ℝ) ((⟨226397,327680,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3470_eq derivativeCell3470_sign

private theorem derivativeNode397_13_1488 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨226397,327680,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode397_14_2976 derivativeNode397_14_2977

private theorem derivativeNode397_13_1489 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨226397,327680,by decide,by decide⟩ : ℚ):ℝ) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3471_eq derivativeCell3471_sign

private theorem derivativeNode397_12_744 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode397_13_1488 derivativeNode397_13_1489

private theorem derivativeNode397_12_745 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3472_eq derivativeCell3472_sign

private theorem derivativeNode397_11_372 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode397_12_744 derivativeNode397_12_745

private theorem derivativeNode397_11_373 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3473_eq derivativeCell3473_sign

private theorem derivativeNode397_10_186 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode397_11_372 derivativeNode397_11_373

private theorem derivativeNode397_10_187 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3474_eq derivativeCell3474_sign

private theorem derivativeNode397_9_93 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode397_10_186 derivativeNode397_10_187

theorem derivativeRegion397 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode397_9_93

private theorem derivativeNode398_9_94 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) ((⟨70751,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3475_eq derivativeCell3475_sign

private theorem derivativeNode398_9_95 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨70751,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3476_eq derivativeCell3476_sign

private theorem derivativeNode398_8_47 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode398_9_94 derivativeNode398_9_95

theorem derivativeRegion398 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode398_8_47

private theorem derivativeNode399_8_48 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨35377,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3477_eq derivativeCell3477_sign

private theorem derivativeNode399_8_49 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨35377,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17689,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3478_eq derivativeCell3478_sign

private theorem derivativeNode399_7_24 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17689,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode399_8_48 derivativeNode399_8_49

private theorem derivativeNode399_7_25 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨17689,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3479_eq derivativeCell3479_sign

private theorem derivativeNode399_6_12 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode399_7_24 derivativeNode399_7_25

private theorem derivativeNode399_6_13 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3480_eq derivativeCell3480_sign

private theorem derivativeNode399_5_6 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode399_6_12 derivativeNode399_6_13

private theorem derivativeNode399_5_7 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3481_eq derivativeCell3481_sign

private theorem derivativeNode399_4_3 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode399_5_6 derivativeNode399_5_7

theorem derivativeRegion399 : BoolMonotoneOn (derivativeFunction ⟨2,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode399_4_3

end Frankl.CertificateFeature
