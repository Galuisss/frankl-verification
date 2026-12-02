import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeCells.Part047
import Frankl.CertificateDerivativeCells.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode152_7_32 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17697,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3043_eq derivativeCell3043_sign

private theorem derivativeNode152_7_33 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17697,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨8849,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3044_eq derivativeCell3044_sign

private theorem derivativeNode152_6_16 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨8849,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_7_32 derivativeNode152_7_33

private theorem derivativeNode152_7_34 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8849,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17699,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3045_eq derivativeCell3045_sign

private theorem derivativeNode152_7_35 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17699,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨177,256,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3046_eq derivativeCell3046_sign

private theorem derivativeNode152_6_17 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8849,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨177,256,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_7_34 derivativeNode152_7_35

private theorem derivativeNode152_5_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨177,256,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_6_16 derivativeNode152_6_17

private theorem derivativeNode152_6_18 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨177,256,by decide,by decide⟩ : ℚ):ℝ) ((⟨8851,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3047_eq derivativeCell3047_sign

private theorem derivativeNode152_6_19 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8851,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨2213,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3048_eq derivativeCell3048_sign

private theorem derivativeNode152_5_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨177,256,by decide,by decide⟩ : ℚ):ℝ) ((⟨2213,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_6_18 derivativeNode152_6_19

private theorem derivativeNode152_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨2213,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_5_8 derivativeNode152_5_9

private theorem derivativeNode152_6_20 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2213,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨8853,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3049_eq derivativeCell3049_sign

private theorem derivativeNode152_6_21 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8853,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4427,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3050_eq derivativeCell3050_sign

private theorem derivativeNode152_5_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2213,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4427,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_6_20 derivativeNode152_6_21

private theorem derivativeNode152_6_22 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4427,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1771,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3051_eq derivativeCell3051_sign

private theorem derivativeNode152_6_23 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1771,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3052_eq derivativeCell3052_sign

private theorem derivativeNode152_5_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4427,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_6_22 derivativeNode152_6_23

private theorem derivativeNode152_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2213,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_5_10 derivativeNode152_5_11

private theorem derivativeNode152_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_4_4 derivativeNode152_4_5

private theorem derivativeNode152_5_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨4429,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3053_eq derivativeCell3053_sign

private theorem derivativeNode152_5_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4429,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨443,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3054_eq derivativeCell3054_sign

private theorem derivativeNode152_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨443,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_5_12 derivativeNode152_5_13

private theorem derivativeNode152_5_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨443,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨4431,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3055_eq derivativeCell3055_sign

private theorem derivativeNode152_5_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4431,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3056_eq derivativeCell3056_sign

private theorem derivativeNode152_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨443,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_5_14 derivativeNode152_5_15

private theorem derivativeNode152_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1107,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_4_6 derivativeNode152_4_7

private theorem derivativeNode152_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode152_3_2 derivativeNode152_3_3

theorem derivativeRegion152 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode152_2_1

private theorem derivativeNode153_5_16 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨4433,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3057_eq derivativeCell3057_sign

private theorem derivativeNode153_5_17 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4433,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2217,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3058_eq derivativeCell3058_sign

private theorem derivativeNode153_4_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2217,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode153_5_16 derivativeNode153_5_17

private theorem derivativeNode153_4_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2217,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1109,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3059_eq derivativeCell3059_sign

private theorem derivativeNode153_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1109,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode153_4_8 derivativeNode153_4_9

private theorem derivativeNode153_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1109,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2219,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3060_eq derivativeCell3060_sign

private theorem derivativeNode153_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2219,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨111,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3061_eq derivativeCell3061_sign

private theorem derivativeNode153_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1109,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨111,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode153_4_10 derivativeNode153_4_11

private theorem derivativeNode153_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨111,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode153_3_4 derivativeNode153_3_5

private theorem derivativeNode153_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨111,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨2221,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3062_eq derivativeCell3062_sign

private theorem derivativeNode153_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2221,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1111,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3063_eq derivativeCell3063_sign

private theorem derivativeNode153_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨111,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨1111,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode153_4_12 derivativeNode153_4_13

private theorem derivativeNode153_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1111,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2223,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3064_eq derivativeCell3064_sign

private theorem derivativeNode153_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2223,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3065_eq derivativeCell3065_sign

private theorem derivativeNode153_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1111,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode153_4_14 derivativeNode153_4_15

private theorem derivativeNode153_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨111,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode153_3_6 derivativeNode153_3_7

private theorem derivativeNode153_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode153_2_2 derivativeNode153_2_3

theorem derivativeRegion153 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨277,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode153_1_1

private theorem derivativeNode154_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1113,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3066_eq derivativeCell3066_sign

private theorem derivativeNode154_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1113,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨557,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3067_eq derivativeCell3067_sign

private theorem derivativeNode154_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨557,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode154_3_0 derivativeNode154_3_1

private theorem derivativeNode154_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨557,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨223,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3068_eq derivativeCell3068_sign

private theorem derivativeNode154_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨223,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3069_eq derivativeCell3069_sign

private theorem derivativeNode154_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨557,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode154_3_2 derivativeNode154_3_3

private theorem derivativeNode154_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode154_2_0 derivativeNode154_2_1

private theorem derivativeNode154_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1117,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3070_eq derivativeCell3070_sign

private theorem derivativeNode154_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1117,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨559,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3071_eq derivativeCell3071_sign

private theorem derivativeNode154_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨559,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode154_3_4 derivativeNode154_3_5

private theorem derivativeNode154_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨559,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3072_eq derivativeCell3072_sign

private theorem derivativeNode154_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode154_2_2 derivativeNode154_2_3

private theorem derivativeNode154_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode154_1_0 derivativeNode154_1_1

theorem derivativeRegion154 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode154_0_0

private theorem derivativeNode155_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨561,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3073_eq derivativeCell3073_sign

private theorem derivativeNode155_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨561,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨281,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3074_eq derivativeCell3074_sign

private theorem derivativeNode155_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨281,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode155_2_0 derivativeNode155_2_1

private theorem derivativeNode155_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨281,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨563,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3075_eq derivativeCell3075_sign

private theorem derivativeNode155_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨563,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3076_eq derivativeCell3076_sign

private theorem derivativeNode155_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨281,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode155_2_2 derivativeNode155_2_3

private theorem derivativeNode155_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode155_1_0 derivativeNode155_1_1

theorem derivativeRegion155 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode155_0_0

private theorem derivativeNode156_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨113,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3077_eq derivativeCell3077_sign

private theorem derivativeNode156_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨113,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨283,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3078_eq derivativeCell3078_sign

private theorem derivativeNode156_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨283,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode156_2_0 derivativeNode156_2_1

private theorem derivativeNode156_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨283,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3079_eq derivativeCell3079_sign

private theorem derivativeNode156_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode156_1_0 derivativeNode156_1_1

theorem derivativeRegion156 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode156_0_0

private theorem derivativeNode157_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨57,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3080_eq derivativeCell3080_sign

private theorem derivativeNode157_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨57,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3081_eq derivativeCell3081_sign

private theorem derivativeNode157_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode157_1_0 derivativeNode157_1_1

theorem derivativeRegion157 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode157_0_0

private theorem derivativeNode158_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨287,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3082_eq derivativeCell3082_sign

private theorem derivativeNode158_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨287,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3083_eq derivativeCell3083_sign

private theorem derivativeNode158_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode158_1_0 derivativeNode158_1_1

theorem derivativeRegion158 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode158_0_0

private theorem derivativeNode159_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨289,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3084_eq derivativeCell3084_sign

private theorem derivativeNode159_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨289,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3085_eq derivativeCell3085_sign

private theorem derivativeNode159_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode159_1_0 derivativeNode159_1_1

theorem derivativeRegion159 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode159_0_0

end Frankl.CertificateFeature
