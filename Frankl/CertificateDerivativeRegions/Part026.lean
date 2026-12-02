import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part024
import Frankl.CertificateDerivativeCells.Part049
import Frankl.CertificateDerivativeCells.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode208_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨193,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨773,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3139_eq derivativeCell3139_sign

private theorem derivativeNode208_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨773,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨387,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3140_eq derivativeCell3140_sign

private theorem derivativeNode208_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨193,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨387,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode208_2_0 derivativeNode208_2_1

private theorem derivativeNode208_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨387,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,32,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3141_eq derivativeCell3141_sign

private theorem derivativeNode208_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,32,by decide,by decide⟩ : ℚ):ℝ) ((⟨1551,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3142_eq derivativeCell3142_sign

private theorem derivativeNode208_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1551,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3143_eq derivativeCell3143_sign

private theorem derivativeNode208_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,32,by decide,by decide⟩ : ℚ):ℝ) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode208_3_6 derivativeNode208_3_7

private theorem derivativeNode208_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨387,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode208_2_2 derivativeNode208_2_3

private theorem derivativeNode208_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨193,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode208_1_0 derivativeNode208_1_1

theorem derivativeRegion208 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨193,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode208_0_0

private theorem derivativeNode209_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨1553,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3144_eq derivativeCell3144_sign

private theorem derivativeNode209_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1553,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨777,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3145_eq derivativeCell3145_sign

private theorem derivativeNode209_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨777,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_3_0 derivativeNode209_3_1

private theorem derivativeNode209_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨777,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨311,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3146_eq derivativeCell3146_sign

private theorem derivativeNode209_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨311,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨389,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3147_eq derivativeCell3147_sign

private theorem derivativeNode209_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨777,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨389,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_3_2 derivativeNode209_3_3

private theorem derivativeNode209_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨389,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_2_0 derivativeNode209_2_1

private theorem derivativeNode209_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨389,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1557,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3148_eq derivativeCell3148_sign

private theorem derivativeNode209_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1557,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨623,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3149_eq derivativeCell3149_sign

private theorem derivativeNode209_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨623,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨779,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3150_eq derivativeCell3150_sign

private theorem derivativeNode209_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1557,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨779,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_4_10 derivativeNode209_4_11

private theorem derivativeNode209_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨389,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨779,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_3_4 derivativeNode209_3_5

private theorem derivativeNode209_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨779,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3117,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3151_eq derivativeCell3151_sign

private theorem derivativeNode209_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3117,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1559,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3152_eq derivativeCell3152_sign

private theorem derivativeNode209_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨779,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1559,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_4_12 derivativeNode209_4_13

private theorem derivativeNode209_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1559,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3119,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3153_eq derivativeCell3153_sign

private theorem derivativeNode209_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3119,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3154_eq derivativeCell3154_sign

private theorem derivativeNode209_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1559,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_4_14 derivativeNode209_4_15

private theorem derivativeNode209_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨779,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_3_6 derivativeNode209_3_7

private theorem derivativeNode209_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨389,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_2_2 derivativeNode209_2_3

private theorem derivativeNode209_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode209_1_0 derivativeNode209_1_1

theorem derivativeRegion209 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨97,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode209_0_0

private theorem derivativeNode210_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨3121,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3155_eq derivativeCell3155_sign

private theorem derivativeNode210_5_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3121,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨6243,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3156_eq derivativeCell3156_sign

private theorem derivativeNode210_5_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6243,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1561,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3157_eq derivativeCell3157_sign

private theorem derivativeNode210_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3121,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1561,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_5_2 derivativeNode210_5_3

private theorem derivativeNode210_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨1561,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_4_0 derivativeNode210_4_1

private theorem derivativeNode210_5_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1561,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1249,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3158_eq derivativeCell3158_sign

private theorem derivativeNode210_5_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1249,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨3123,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3159_eq derivativeCell3159_sign

private theorem derivativeNode210_4_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1561,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3123,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_5_4 derivativeNode210_5_5

private theorem derivativeNode210_5_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3123,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨6247,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3160_eq derivativeCell3160_sign

private theorem derivativeNode210_5_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6247,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨781,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3161_eq derivativeCell3161_sign

private theorem derivativeNode210_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3123,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨781,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_5_6 derivativeNode210_5_7

private theorem derivativeNode210_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1561,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨781,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_4_2 derivativeNode210_4_3

private theorem derivativeNode210_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨781,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_3_0 derivativeNode210_3_1

private theorem derivativeNode210_5_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨781,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨6249,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3162_eq derivativeCell3162_sign

private theorem derivativeNode210_6_18 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6249,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨12499,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3163_eq derivativeCell3163_sign

private theorem derivativeNode210_6_19 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12499,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨125,128,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3164_eq derivativeCell3164_sign

private theorem derivativeNode210_5_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6249,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨125,128,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_6_18 derivativeNode210_6_19

private theorem derivativeNode210_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨781,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨125,128,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_5_8 derivativeNode210_5_9

private theorem derivativeNode210_6_20 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨125,128,by decide,by decide⟩ : ℚ):ℝ) ((⟨12501,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3165_eq derivativeCell3165_sign

private theorem derivativeNode210_6_21 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12501,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨6251,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3166_eq derivativeCell3166_sign

private theorem derivativeNode210_5_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨125,128,by decide,by decide⟩ : ℚ):ℝ) ((⟨6251,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_6_20 derivativeNode210_6_21

private theorem derivativeNode210_6_22 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6251,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨12503,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3167_eq derivativeCell3167_sign

private theorem derivativeNode210_6_23 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12503,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1563,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3168_eq derivativeCell3168_sign

private theorem derivativeNode210_5_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6251,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1563,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_6_22 derivativeNode210_6_23

private theorem derivativeNode210_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨125,128,by decide,by decide⟩ : ℚ):ℝ) ((⟨1563,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_5_10 derivativeNode210_5_11

private theorem derivativeNode210_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨781,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1563,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_4_4 derivativeNode210_4_5

private theorem derivativeNode210_6_24 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1563,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2501,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3169_eq derivativeCell3169_sign

private theorem derivativeNode210_7_50 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2501,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨25011,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3170_eq derivativeCell3170_sign

private theorem derivativeNode210_7_51 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25011,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨6253,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3171_eq derivativeCell3171_sign

private theorem derivativeNode210_6_25 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2501,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨6253,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_7_50 derivativeNode210_7_51

private theorem derivativeNode210_5_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1563,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨6253,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_6_24 derivativeNode210_6_25

private theorem derivativeNode210_7_52 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6253,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨25013,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3172_eq derivativeCell3172_sign

private theorem derivativeNode210_7_53 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25013,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨12507,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3173_eq derivativeCell3173_sign

private theorem derivativeNode210_6_26 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6253,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨12507,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_7_52 derivativeNode210_7_53

private theorem derivativeNode210_7_54 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12507,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨5003,5120,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3174_eq derivativeCell3174_sign

private theorem derivativeNode210_7_55 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨5003,5120,by decide,by decide⟩ : ℚ):ℝ) ((⟨3127,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3175_eq derivativeCell3175_sign

private theorem derivativeNode210_6_27 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12507,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3127,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_7_54 derivativeNode210_7_55

private theorem derivativeNode210_5_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6253,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3127,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_6_26 derivativeNode210_6_27

private theorem derivativeNode210_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1563,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3127,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_5_12 derivativeNode210_5_13

private theorem derivativeNode210_7_56 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3127,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨25017,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3176_eq derivativeCell3176_sign

private theorem derivativeNode210_7_57 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25017,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨12509,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3177_eq derivativeCell3177_sign

private theorem derivativeNode210_6_28 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3127,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨12509,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_7_56 derivativeNode210_7_57

private theorem derivativeNode210_8_116 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12509,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨50037,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3178_eq derivativeCell3178_sign

private theorem derivativeNode210_8_117 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨50037,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨25019,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3179_eq derivativeCell3179_sign

private theorem derivativeNode210_7_58 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12509,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨25019,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_8_116 derivativeNode210_8_117

private theorem derivativeNode210_8_118 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25019,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨50039,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3180_eq derivativeCell3180_sign

private theorem derivativeNode210_8_119 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨50039,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1251,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3181_eq derivativeCell3181_sign

private theorem derivativeNode210_7_59 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25019,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1251,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_8_118 derivativeNode210_8_119

private theorem derivativeNode210_6_29 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12509,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1251,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_7_58 derivativeNode210_7_59

private theorem derivativeNode210_5_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3127,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1251,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_6_28 derivativeNode210_6_29

private theorem derivativeNode210_8_120 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1251,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨50041,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3182_eq derivativeCell3182_sign

private theorem derivativeNode210_8_121 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨50041,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨25021,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3183_eq derivativeCell3183_sign

private theorem derivativeNode210_7_60 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1251,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨25021,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_8_120 derivativeNode210_8_121

private theorem derivativeNode210_8_122 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25021,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨50043,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3184_eq derivativeCell3184_sign

private theorem derivativeNode210_9_246 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨50043,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨100087,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3185_eq derivativeCell3185_sign

private theorem derivativeNode210_9_247 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨100087,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨12511,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3186_eq derivativeCell3186_sign

private theorem derivativeNode210_8_123 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨50043,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨12511,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_9_246 derivativeNode210_9_247

private theorem derivativeNode210_7_61 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25021,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨12511,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_8_122 derivativeNode210_8_123

private theorem derivativeNode210_6_30 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1251,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨12511,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_7_60 derivativeNode210_7_61

private theorem derivativeNode210_9_248 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12511,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨100089,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3187_eq derivativeCell3187_sign

private theorem derivativeNode210_9_249 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨100089,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨10009,10240,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3188_eq derivativeCell3188_sign

private theorem derivativeNode210_8_124 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12511,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨10009,10240,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_9_248 derivativeNode210_9_249

private theorem derivativeNode210_9_250 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨10009,10240,by decide,by decide⟩ : ℚ):ℝ) ((⟨100091,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3189_eq derivativeCell3189_sign

private theorem derivativeNode210_9_251 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨100091,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨25023,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3190_eq derivativeCell3190_sign

private theorem derivativeNode210_8_125 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨10009,10240,by decide,by decide⟩ : ℚ):ℝ) ((⟨25023,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_9_250 derivativeNode210_9_251

private theorem derivativeNode210_7_62 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12511,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨25023,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_8_124 derivativeNode210_8_125

private theorem derivativeNode210_9_252 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25023,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨100093,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3191_eq derivativeCell3191_sign

private theorem derivativeNode210_9_253 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨100093,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨50047,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3192_eq derivativeCell3192_sign

private theorem derivativeNode210_8_126 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25023,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨50047,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_9_252 derivativeNode210_9_253

private theorem derivativeNode210_10_508 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨50047,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨200189,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3193_eq derivativeCell3193_sign

private theorem derivativeNode210_10_509 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨200189,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨20019,20480,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3194_eq derivativeCell3194_sign

private theorem derivativeNode210_9_254 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨50047,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨20019,20480,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_10_508 derivativeNode210_10_509

private theorem derivativeNode210_10_510 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨20019,20480,by decide,by decide⟩ : ℚ):ℝ) ((⟨200191,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3195_eq derivativeCell3195_sign

private theorem derivativeNode210_10_511 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨200191,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3196_eq derivativeCell3196_sign

private theorem derivativeNode210_9_255 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨20019,20480,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_10_510 derivativeNode210_10_511

private theorem derivativeNode210_8_127 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨50047,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_9_254 derivativeNode210_9_255

private theorem derivativeNode210_7_63 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25023,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_8_126 derivativeNode210_8_127

private theorem derivativeNode210_6_31 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨12511,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_7_62 derivativeNode210_7_63

private theorem derivativeNode210_5_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1251,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_6_30 derivativeNode210_6_31

private theorem derivativeNode210_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3127,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_5_14 derivativeNode210_5_15

private theorem derivativeNode210_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1563,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_4_6 derivativeNode210_4_7

private theorem derivativeNode210_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨781,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_3_2 derivativeNode210_3_3

private theorem derivativeNode210_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode210_2_0 derivativeNode210_2_1

theorem derivativeRegion210 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨391,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode210_1_0

private theorem derivativeNode211_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨3137,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3197_eq derivativeCell3197_sign

private theorem derivativeNode211_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3137,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1569,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3198_eq derivativeCell3198_sign

private theorem derivativeNode211_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨1569,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_4_0 derivativeNode211_4_1

private theorem derivativeNode211_4_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1569,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3139,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3199_eq derivativeCell3199_sign

private theorem derivativeNode211_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3139,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨157,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3200_eq derivativeCell3200_sign

private theorem derivativeNode211_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1569,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨157,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_4_2 derivativeNode211_4_3

private theorem derivativeNode211_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨157,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_3_0 derivativeNode211_3_1

private theorem derivativeNode211_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨157,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨3141,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3201_eq derivativeCell3201_sign

private theorem derivativeNode211_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3141,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1571,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3202_eq derivativeCell3202_sign

private theorem derivativeNode211_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨157,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨1571,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_4_4 derivativeNode211_4_5

private theorem derivativeNode211_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1571,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3143,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3203_eq derivativeCell3203_sign

private theorem derivativeNode211_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3143,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨393,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3204_eq derivativeCell3204_sign

private theorem derivativeNode211_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1571,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨393,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_4_6 derivativeNode211_4_7

private theorem derivativeNode211_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨157,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨393,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_3_2 derivativeNode211_3_3

private theorem derivativeNode211_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨393,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_2_0 derivativeNode211_2_1

private theorem derivativeNode211_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨393,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1573,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3205_eq derivativeCell3205_sign

private theorem derivativeNode211_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1573,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨787,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3206_eq derivativeCell3206_sign

private theorem derivativeNode211_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨393,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨787,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_3_4 derivativeNode211_3_5

private theorem derivativeNode211_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨787,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨63,64,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3207_eq derivativeCell3207_sign

private theorem derivativeNode211_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨63,64,by decide,by decide⟩ : ℚ):ℝ) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3208_eq derivativeCell3208_sign

private theorem derivativeNode211_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨787,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_3_6 derivativeNode211_3_7

private theorem derivativeNode211_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨393,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_2_2 derivativeNode211_2_3

private theorem derivativeNode211_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode211_1_0 derivativeNode211_1_1

theorem derivativeRegion211 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode211_0_0

private theorem derivativeNode212_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1577,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3209_eq derivativeCell3209_sign

private theorem derivativeNode212_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1577,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨789,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3210_eq derivativeCell3210_sign

private theorem derivativeNode212_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨789,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode212_3_0 derivativeNode212_3_1

private theorem derivativeNode212_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨789,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1579,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3211_eq derivativeCell3211_sign

private theorem derivativeNode212_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1579,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,80,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3212_eq derivativeCell3212_sign

private theorem derivativeNode212_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨789,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,80,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode212_3_2 derivativeNode212_3_3

private theorem derivativeNode212_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,80,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode212_2_0 derivativeNode212_2_1

private theorem derivativeNode212_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨79,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨1581,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3213_eq derivativeCell3213_sign

private theorem derivativeNode212_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1581,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨791,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3214_eq derivativeCell3214_sign

private theorem derivativeNode212_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨79,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨791,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode212_3_4 derivativeNode212_3_5

private theorem derivativeNode212_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨791,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1583,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3215_eq derivativeCell3215_sign

private theorem derivativeNode212_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1583,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨99,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3216_eq derivativeCell3216_sign

private theorem derivativeNode212_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨791,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨99,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode212_3_6 derivativeNode212_3_7

private theorem derivativeNode212_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨79,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨99,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode212_2_2 derivativeNode212_2_3

private theorem derivativeNode212_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨99,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode212_1_0 derivativeNode212_1_1

theorem derivativeRegion212 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨197,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨99,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode212_0_0

private theorem derivativeNode213_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨99,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨793,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3217_eq derivativeCell3217_sign

private theorem derivativeNode213_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨793,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨397,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3218_eq derivativeCell3218_sign

private theorem derivativeNode213_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨99,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨397,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode213_2_0 derivativeNode213_2_1

private theorem derivativeNode213_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨397,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨159,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3219_eq derivativeCell3219_sign

private theorem derivativeNode213_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨159,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨199,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3220_eq derivativeCell3220_sign

private theorem derivativeNode213_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨397,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨199,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode213_2_2 derivativeNode213_2_3

private theorem derivativeNode213_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨99,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨199,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode213_1_0 derivativeNode213_1_1

theorem derivativeRegion213 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨99,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨199,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode213_0_0

private theorem derivativeNode214_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨199,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1593,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3221_eq derivativeCell3221_sign

private theorem derivativeNode214_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1593,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨797,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3222_eq derivativeCell3222_sign

private theorem derivativeNode214_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨199,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨797,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode214_3_0 derivativeNode214_3_1

private theorem derivativeNode214_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨797,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨319,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3223_eq derivativeCell3223_sign

private theorem derivativeNode214_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨319,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨399,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3224_eq derivativeCell3224_sign

private theorem derivativeNode214_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨797,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨399,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode214_3_2 derivativeNode214_3_3

private theorem derivativeNode214_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨199,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨399,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode214_2_0 derivativeNode214_2_1

theorem derivativeRegion214 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨199,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨399,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode214_1_0

private theorem derivativeNode215_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨399,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1597,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3225_eq derivativeCell3225_sign

private theorem derivativeNode215_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1597,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨799,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3226_eq derivativeCell3226_sign

private theorem derivativeNode215_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨399,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨799,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode215_3_4 derivativeNode215_3_5

theorem derivativeRegion215 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨399,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨799,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode215_2_2

end Frankl.CertificateFeature
