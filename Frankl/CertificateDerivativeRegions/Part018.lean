import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeCells.Part045
import Frankl.CertificateDerivativeCells.Part046
import Frankl.CertificateDerivativeCells.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode144_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨137,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1097,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2928_eq derivativeCell2928_sign

private theorem derivativeNode144_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1097,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨549,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2929_eq derivativeCell2929_sign

private theorem derivativeNode144_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨137,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨549,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_3_0 derivativeNode144_3_1

private theorem derivativeNode144_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨549,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1099,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2930_eq derivativeCell2930_sign

private theorem derivativeNode144_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1099,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2199,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2931_eq derivativeCell2931_sign

private theorem derivativeNode144_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2199,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2932_eq derivativeCell2932_sign

private theorem derivativeNode144_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1099,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_4_6 derivativeNode144_4_7

private theorem derivativeNode144_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨549,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_3_2 derivativeNode144_3_3

private theorem derivativeNode144_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨137,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_2_0 derivativeNode144_2_1

private theorem derivativeNode144_4_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) ((⟨2201,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2933_eq derivativeCell2933_sign

private theorem derivativeNode144_4_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2201,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1101,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2934_eq derivativeCell2934_sign

private theorem derivativeNode144_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) ((⟨1101,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_4_8 derivativeNode144_4_9

private theorem derivativeNode144_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1101,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2203,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2935_eq derivativeCell2935_sign

private theorem derivativeNode144_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2203,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨551,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2936_eq derivativeCell2936_sign

private theorem derivativeNode144_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1101,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨551,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_4_10 derivativeNode144_4_11

private theorem derivativeNode144_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) ((⟨551,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_3_4 derivativeNode144_3_5

private theorem derivativeNode144_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨551,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨441,640,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2937_eq derivativeCell2937_sign

private theorem derivativeNode144_5_26 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨441,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨4411,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2938_eq derivativeCell2938_sign

private theorem derivativeNode144_5_27 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4411,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1103,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2939_eq derivativeCell2939_sign

private theorem derivativeNode144_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨441,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨1103,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_5_26 derivativeNode144_5_27

private theorem derivativeNode144_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨551,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1103,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_4_12 derivativeNode144_4_13

private theorem derivativeNode144_5_28 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1103,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨4413,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2940_eq derivativeCell2940_sign

private theorem derivativeNode144_5_29 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4413,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2207,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2941_eq derivativeCell2941_sign

private theorem derivativeNode144_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1103,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2207,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_5_28 derivativeNode144_5_29

private theorem derivativeNode144_5_30 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2207,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨883,1280,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2942_eq derivativeCell2942_sign

private theorem derivativeNode144_5_31 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨883,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2943_eq derivativeCell2943_sign

private theorem derivativeNode144_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2207,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_5_30 derivativeNode144_5_31

private theorem derivativeNode144_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1103,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_4_14 derivativeNode144_4_15

private theorem derivativeNode144_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨551,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_3_6 derivativeNode144_3_7

private theorem derivativeNode144_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,16,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_2_2 derivativeNode144_2_3

private theorem derivativeNode144_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨137,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode144_1_0 derivativeNode144_1_1

theorem derivativeRegion144 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨137,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode144_0_0

private theorem derivativeNode145_6_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨8833,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2944_eq derivativeCell2944_sign

private theorem derivativeNode145_6_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8833,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4417,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2945_eq derivativeCell2945_sign

private theorem derivativeNode145_5_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨4417,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_6_0 derivativeNode145_6_1

private theorem derivativeNode145_6_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4417,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1767,2560,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2946_eq derivativeCell2946_sign

private theorem derivativeNode145_6_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1767,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨2209,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2947_eq derivativeCell2947_sign

private theorem derivativeNode145_5_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4417,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2209,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_6_2 derivativeNode145_6_3

private theorem derivativeNode145_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨2209,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_5_0 derivativeNode145_5_1

private theorem derivativeNode145_6_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2209,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨8837,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2948_eq derivativeCell2948_sign

private theorem derivativeNode145_7_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8837,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨707,1024,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2949_eq derivativeCell2949_sign

private theorem derivativeNode145_7_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨707,1024,by decide,by decide⟩ : ℚ):ℝ) ((⟨4419,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2950_eq derivativeCell2950_sign

private theorem derivativeNode145_6_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8837,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4419,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_7_10 derivativeNode145_7_11

private theorem derivativeNode145_5_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2209,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4419,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_6_4 derivativeNode145_6_5

private theorem derivativeNode145_7_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4419,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨17677,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2951_eq derivativeCell2951_sign

private theorem derivativeNode145_7_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17677,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨8839,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2952_eq derivativeCell2952_sign

private theorem derivativeNode145_6_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4419,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨8839,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_7_12 derivativeNode145_7_13

private theorem derivativeNode145_7_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8839,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17679,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2953_eq derivativeCell2953_sign

private theorem derivativeNode145_7_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17679,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2954_eq derivativeCell2954_sign

private theorem derivativeNode145_6_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8839,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_7_14 derivativeNode145_7_15

private theorem derivativeNode145_5_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4419,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_6_6 derivativeNode145_6_7

private theorem derivativeNode145_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2209,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_5_2 derivativeNode145_5_3

private theorem derivativeNode145_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode145_4_0 derivativeNode145_4_1

theorem derivativeRegion145 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode145_3_0

private theorem derivativeNode146_7_16 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨17681,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2955_eq derivativeCell2955_sign

private theorem derivativeNode146_8_34 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17681,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨35363,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2956_eq derivativeCell2956_sign

private theorem derivativeNode146_8_35 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35363,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨8841,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2957_eq derivativeCell2957_sign

private theorem derivativeNode146_7_17 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17681,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨8841,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode146_8_34 derivativeNode146_8_35

private theorem derivativeNode146_6_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨8841,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode146_7_16 derivativeNode146_7_17

private theorem derivativeNode146_8_36 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8841,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7073,10240,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2958_eq derivativeCell2958_sign

private theorem derivativeNode146_8_37 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7073,10240,by decide,by decide⟩ : ℚ):ℝ) ((⟨17683,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2959_eq derivativeCell2959_sign

private theorem derivativeNode146_7_18 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8841,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17683,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode146_8_36 derivativeNode146_8_37

private theorem derivativeNode146_8_38 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17683,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨35367,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2960_eq derivativeCell2960_sign

private theorem derivativeNode146_8_39 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35367,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2961_eq derivativeCell2961_sign

private theorem derivativeNode146_7_19 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17683,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode146_8_38 derivativeNode146_8_39

private theorem derivativeNode146_6_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8841,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode146_7_18 derivativeNode146_7_19

private theorem derivativeNode146_5_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode146_6_8 derivativeNode146_6_9

theorem derivativeRegion146 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨221,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode146_5_4

private theorem derivativeNode147_9_80 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨70737,102400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2962_eq derivativeCell2962_sign

private theorem derivativeNode147_9_81 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70737,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨35369,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2963_eq derivativeCell2963_sign

private theorem derivativeNode147_8_40 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨35369,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode147_9_80 derivativeNode147_9_81

private theorem derivativeNode147_9_82 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35369,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨70739,102400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2964_eq derivativeCell2964_sign

private theorem derivativeNode147_9_83 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70739,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3537,5120,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2965_eq derivativeCell2965_sign

private theorem derivativeNode147_8_41 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35369,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3537,5120,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode147_9_82 derivativeNode147_9_83

private theorem derivativeNode147_7_20 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3537,5120,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode147_8_40 derivativeNode147_8_41

private theorem derivativeNode147_9_84 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3537,5120,by decide,by decide⟩ : ℚ):ℝ) ((⟨70741,102400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2966_eq derivativeCell2966_sign

private theorem derivativeNode147_9_85 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70741,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨35371,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2967_eq derivativeCell2967_sign

private theorem derivativeNode147_8_42 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3537,5120,by decide,by decide⟩ : ℚ):ℝ) ((⟨35371,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode147_9_84 derivativeNode147_9_85

private theorem derivativeNode147_9_86 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35371,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨70743,102400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2968_eq derivativeCell2968_sign

private theorem derivativeNode147_10_174 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70743,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨141487,204800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2969_eq derivativeCell2969_sign

private theorem derivativeNode147_10_175 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141487,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2970_eq derivativeCell2970_sign

private theorem derivativeNode147_9_87 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70743,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode147_10_174 derivativeNode147_10_175

private theorem derivativeNode147_8_43 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35371,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode147_9_86 derivativeNode147_9_87

private theorem derivativeNode147_7_21 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3537,5120,by decide,by decide⟩ : ℚ):ℝ) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode147_8_42 derivativeNode147_8_43

private theorem derivativeNode147_6_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode147_7_20 derivativeNode147_7_21

theorem derivativeRegion147 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4421,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode147_6_10

private theorem derivativeNode148_10_176 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨141489,204800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2971_eq derivativeCell2971_sign

private theorem derivativeNode148_10_177 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141489,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨14149,20480,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2972_eq derivativeCell2972_sign

private theorem derivativeNode148_9_88 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨14149,20480,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_10_176 derivativeNode148_10_177

private theorem derivativeNode148_10_178 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨14149,20480,by decide,by decide⟩ : ℚ):ℝ) ((⟨141491,204800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2973_eq derivativeCell2973_sign

private theorem derivativeNode148_10_179 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141491,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2974_eq derivativeCell2974_sign

private theorem derivativeNode148_9_89 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨14149,20480,by decide,by decide⟩ : ℚ):ℝ) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_10_178 derivativeNode148_10_179

private theorem derivativeNode148_8_44 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_9_88 derivativeNode148_9_89

private theorem derivativeNode148_11_360 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨56597,81920,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2975_eq derivativeCell2975_sign

private theorem derivativeNode148_11_361 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨56597,81920,by decide,by decide⟩ : ℚ):ℝ) ((⟨141493,204800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2976_eq derivativeCell2976_sign

private theorem derivativeNode148_10_180 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨141493,204800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_11_360 derivativeNode148_11_361

private theorem derivativeNode148_11_362 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141493,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨282987,409600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2977_eq derivativeCell2977_sign

private theorem derivativeNode148_11_363 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282987,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨70747,102400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2978_eq derivativeCell2978_sign

private theorem derivativeNode148_10_181 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141493,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨70747,102400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_11_362 derivativeNode148_11_363

private theorem derivativeNode148_9_90 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨70747,102400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_10_180 derivativeNode148_10_181

private theorem derivativeNode148_11_364 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70747,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨282989,409600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2979_eq derivativeCell2979_sign

private theorem derivativeNode148_11_365 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282989,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨28299,40960,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2980_eq derivativeCell2980_sign

private theorem derivativeNode148_10_182 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70747,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨28299,40960,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_11_364 derivativeNode148_11_365

private theorem derivativeNode148_12_732 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨28299,40960,by decide,by decide⟩ : ℚ):ℝ) ((⟨565981,819200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2981_eq derivativeCell2981_sign

private theorem derivativeNode148_12_733 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨565981,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨282991,409600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2982_eq derivativeCell2982_sign

private theorem derivativeNode148_11_366 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨28299,40960,by decide,by decide⟩ : ℚ):ℝ) ((⟨282991,409600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_12_732 derivativeNode148_12_733

private theorem derivativeNode148_12_734 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282991,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨565983,819200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2983_eq derivativeCell2983_sign

private theorem derivativeNode148_12_735 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨565983,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2984_eq derivativeCell2984_sign

private theorem derivativeNode148_11_367 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282991,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_12_734 derivativeNode148_12_735

private theorem derivativeNode148_10_183 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨28299,40960,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_11_366 derivativeNode148_11_367

private theorem derivativeNode148_9_91 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70747,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_10_182 derivativeNode148_10_183

private theorem derivativeNode148_8_45 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35373,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_9_90 derivativeNode148_9_91

private theorem derivativeNode148_7_22 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode148_8_44 derivativeNode148_8_45

theorem derivativeRegion148 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8843,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17687,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode148_7_22

private theorem derivativeNode149_16_11904 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨9055873,13107200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2985_eq derivativeCell2985_sign

private theorem derivativeNode149_16_11905 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9055873,13107200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4527937,6553600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2986_eq derivativeCell2986_sign

private theorem derivativeNode149_15_5952 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨4527937,6553600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_16_11904 derivativeNode149_16_11905

private theorem derivativeNode149_16_11906 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4527937,6553600,by decide,by decide⟩ : ℚ):ℝ) ((⟨362235,524288,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2987_eq derivativeCell2987_sign

private theorem derivativeNode149_16_11907 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨362235,524288,by decide,by decide⟩ : ℚ):ℝ) ((⟨2263969,3276800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2988_eq derivativeCell2988_sign

private theorem derivativeNode149_15_5953 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4527937,6553600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2263969,3276800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_16_11906 derivativeNode149_16_11907

private theorem derivativeNode149_14_2976 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2263969,3276800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_15_5952 derivativeNode149_15_5953

private theorem derivativeNode149_16_11908 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2263969,3276800,by decide,by decide⟩ : ℚ):ℝ) ((⟨9055877,13107200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2989_eq derivativeCell2989_sign

private theorem derivativeNode149_16_11909 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9055877,13107200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4527939,6553600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2990_eq derivativeCell2990_sign

private theorem derivativeNode149_15_5954 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2263969,3276800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4527939,6553600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_16_11908 derivativeNode149_16_11909

private theorem derivativeNode149_15_5955 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4527939,6553600,by decide,by decide⟩ : ℚ):ℝ) ((⟨226397,327680,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2991_eq derivativeCell2991_sign

private theorem derivativeNode149_14_2977 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2263969,3276800,by decide,by decide⟩ : ℚ):ℝ) ((⟨226397,327680,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_15_5954 derivativeNode149_15_5955

private theorem derivativeNode149_13_1488 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨226397,327680,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_14_2976 derivativeNode149_14_2977

private theorem derivativeNode149_15_5956 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨226397,327680,by decide,by decide⟩ : ℚ):ℝ) ((⟨4527941,6553600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2992_eq derivativeCell2992_sign

private theorem derivativeNode149_15_5957 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4527941,6553600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2263971,3276800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2993_eq derivativeCell2993_sign

private theorem derivativeNode149_14_2978 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨226397,327680,by decide,by decide⟩ : ℚ):ℝ) ((⟨2263971,3276800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_15_5956 derivativeNode149_15_5957

private theorem derivativeNode149_15_5958 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2263971,3276800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4527943,6553600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2994_eq derivativeCell2994_sign

private theorem derivativeNode149_15_5959 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4527943,6553600,by decide,by decide⟩ : ℚ):ℝ) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2995_eq derivativeCell2995_sign

private theorem derivativeNode149_14_2979 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2263971,3276800,by decide,by decide⟩ : ℚ):ℝ) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_15_5958 derivativeNode149_15_5959

private theorem derivativeNode149_13_1489 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨226397,327680,by decide,by decide⟩ : ℚ):ℝ) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_14_2978 derivativeNode149_14_2979

private theorem derivativeNode149_12_744 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_13_1488 derivativeNode149_13_1489

private theorem derivativeNode149_15_5960 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨905589,1310720,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2996_eq derivativeCell2996_sign

private theorem derivativeNode149_15_5961 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨905589,1310720,by decide,by decide⟩ : ℚ):ℝ) ((⟨2263973,3276800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2997_eq derivativeCell2997_sign

private theorem derivativeNode149_14_2980 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨2263973,3276800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_15_5960 derivativeNode149_15_5961

private theorem derivativeNode149_14_2981 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2263973,3276800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1131987,1638400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2998_eq derivativeCell2998_sign

private theorem derivativeNode149_13_1490 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1131987,1638400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_14_2980 derivativeNode149_14_2981

private theorem derivativeNode149_14_2982 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1131987,1638400,by decide,by decide⟩ : ℚ):ℝ) ((⟨90559,131072,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2999_eq derivativeCell2999_sign

private theorem derivativeNode149_14_2983 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨90559,131072,by decide,by decide⟩ : ℚ):ℝ) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3000_eq derivativeCell3000_sign

private theorem derivativeNode149_13_1491 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1131987,1638400,by decide,by decide⟩ : ℚ):ℝ) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_14_2982 derivativeNode149_14_2983

private theorem derivativeNode149_12_745 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨565993,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_13_1490 derivativeNode149_13_1491

private theorem derivativeNode149_11_372 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_12_744 derivativeNode149_12_745

private theorem derivativeNode149_14_2984 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2263977,3276800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3001_eq derivativeCell3001_sign

private theorem derivativeNode149_14_2985 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2263977,3276800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1131989,1638400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3002_eq derivativeCell3002_sign

private theorem derivativeNode149_13_1492 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1131989,1638400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_14_2984 derivativeNode149_14_2985

private theorem derivativeNode149_13_1493 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1131989,1638400,by decide,by decide⟩ : ℚ):ℝ) ((⟨113199,163840,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3003_eq derivativeCell3003_sign

private theorem derivativeNode149_12_746 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨113199,163840,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_13_1492 derivativeNode149_13_1493

private theorem derivativeNode149_13_1494 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨113199,163840,by decide,by decide⟩ : ℚ):ℝ) ((⟨1131991,1638400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3004_eq derivativeCell3004_sign

private theorem derivativeNode149_13_1495 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1131991,1638400,by decide,by decide⟩ : ℚ):ℝ) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3005_eq derivativeCell3005_sign

private theorem derivativeNode149_12_747 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨113199,163840,by decide,by decide⟩ : ℚ):ℝ) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_13_1494 derivativeNode149_13_1495

private theorem derivativeNode149_11_373 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282997,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_12_746 derivativeNode149_12_747

private theorem derivativeNode149_10_186 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_11_372 derivativeNode149_11_373

private theorem derivativeNode149_13_1496 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1131993,1638400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3006_eq derivativeCell3006_sign

private theorem derivativeNode149_13_1497 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1131993,1638400,by decide,by decide⟩ : ℚ):ℝ) ((⟨565997,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3007_eq derivativeCell3007_sign

private theorem derivativeNode149_12_748 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨565997,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_13_1496 derivativeNode149_13_1497

private theorem derivativeNode149_13_1498 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨565997,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨226399,327680,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3008_eq derivativeCell3008_sign

private theorem derivativeNode149_13_1499 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨226399,327680,by decide,by decide⟩ : ℚ):ℝ) ((⟨282999,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3009_eq derivativeCell3009_sign

private theorem derivativeNode149_12_749 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨565997,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨282999,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_13_1498 derivativeNode149_13_1499

private theorem derivativeNode149_11_374 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨282999,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_12_748 derivativeNode149_12_749

private theorem derivativeNode149_12_750 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282999,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨565999,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3010_eq derivativeCell3010_sign

private theorem derivativeNode149_12_751 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨565999,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3011_eq derivativeCell3011_sign

private theorem derivativeNode149_11_375 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨282999,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_12_750 derivativeNode149_12_751

private theorem derivativeNode149_10_187 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141499,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_11_374 derivativeNode149_11_375

private theorem derivativeNode149_9_93 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode149_10_186 derivativeNode149_10_187

theorem derivativeRegion149 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70749,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode149_9_93

private theorem derivativeNode150_12_752 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) ((⟨566001,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3012_eq derivativeCell3012_sign

private theorem derivativeNode150_12_753 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨566001,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨283001,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3013_eq derivativeCell3013_sign

private theorem derivativeNode150_11_376 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) ((⟨283001,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode150_12_752 derivativeNode150_12_753

private theorem derivativeNode150_12_754 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨283001,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨566003,819200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3014_eq derivativeCell3014_sign

private theorem derivativeNode150_12_755 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨566003,819200,by decide,by decide⟩ : ℚ):ℝ) ((⟨141501,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3015_eq derivativeCell3015_sign

private theorem derivativeNode150_11_377 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨283001,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨141501,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode150_12_754 derivativeNode150_12_755

private theorem derivativeNode150_10_188 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) ((⟨141501,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode150_11_376 derivativeNode150_11_377

private theorem derivativeNode150_11_378 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141501,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨283003,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3016_eq derivativeCell3016_sign

private theorem derivativeNode150_11_379 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨283003,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨70751,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3017_eq derivativeCell3017_sign

private theorem derivativeNode150_10_189 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141501,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨70751,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode150_11_378 derivativeNode150_11_379

private theorem derivativeNode150_9_94 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) ((⟨70751,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode150_10_188 derivativeNode150_10_189

private theorem derivativeNode150_11_380 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70751,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨56601,81920,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3018_eq derivativeCell3018_sign

private theorem derivativeNode150_11_381 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨56601,81920,by decide,by decide⟩ : ℚ):ℝ) ((⟨141503,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3019_eq derivativeCell3019_sign

private theorem derivativeNode150_10_190 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70751,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨141503,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode150_11_380 derivativeNode150_11_381

private theorem derivativeNode150_11_382 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141503,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨283007,409600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3020_eq derivativeCell3020_sign

private theorem derivativeNode150_11_383 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨283007,409600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3021_eq derivativeCell3021_sign

private theorem derivativeNode150_10_191 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141503,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode150_11_382 derivativeNode150_11_383

private theorem derivativeNode150_9_95 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70751,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode150_10_190 derivativeNode150_10_191

private theorem derivativeNode150_8_47 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode150_9_94 derivativeNode150_9_95

theorem derivativeRegion150 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1415,2048,by decide,by decide⟩ : ℚ):ℝ) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode150_8_47

private theorem derivativeNode151_10_192 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨28301,40960,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3022_eq derivativeCell3022_sign

private theorem derivativeNode151_10_193 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨28301,40960,by decide,by decide⟩ : ℚ):ℝ) ((⟨70753,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3023_eq derivativeCell3023_sign

private theorem derivativeNode151_9_96 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨70753,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_10_192 derivativeNode151_10_193

private theorem derivativeNode151_10_194 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70753,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨141507,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3024_eq derivativeCell3024_sign

private theorem derivativeNode151_10_195 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141507,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨35377,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3025_eq derivativeCell3025_sign

private theorem derivativeNode151_9_97 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70753,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨35377,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_10_194 derivativeNode151_10_195

private theorem derivativeNode151_8_48 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨35377,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_9_96 derivativeNode151_9_97

private theorem derivativeNode151_10_196 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35377,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨141509,204800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3026_eq derivativeCell3026_sign

private theorem derivativeNode151_10_197 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141509,204800,by decide,by decide⟩ : ℚ):ℝ) ((⟨14151,20480,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3027_eq derivativeCell3027_sign

private theorem derivativeNode151_9_98 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35377,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨14151,20480,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_10_196 derivativeNode151_10_197

private theorem derivativeNode151_9_99 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨14151,20480,by decide,by decide⟩ : ℚ):ℝ) ((⟨17689,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3028_eq derivativeCell3028_sign

private theorem derivativeNode151_8_49 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35377,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17689,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_9_98 derivativeNode151_9_99

private theorem derivativeNode151_7_24 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17689,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_8_48 derivativeNode151_8_49

private theorem derivativeNode151_9_100 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17689,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨70757,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3029_eq derivativeCell3029_sign

private theorem derivativeNode151_9_101 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70757,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨35379,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3030_eq derivativeCell3030_sign

private theorem derivativeNode151_8_50 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17689,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨35379,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_9_100 derivativeNode151_9_101

private theorem derivativeNode151_9_102 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35379,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨70759,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3031_eq derivativeCell3031_sign

private theorem derivativeNode151_9_103 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70759,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3032_eq derivativeCell3032_sign

private theorem derivativeNode151_8_51 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35379,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_9_102 derivativeNode151_9_103

private theorem derivativeNode151_7_25 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17689,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_8_50 derivativeNode151_8_51

private theorem derivativeNode151_6_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_7_24 derivativeNode151_7_25

private theorem derivativeNode151_9_104 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨70761,102400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3033_eq derivativeCell3033_sign

private theorem derivativeNode151_9_105 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨70761,102400,by decide,by decide⟩ : ℚ):ℝ) ((⟨35381,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3034_eq derivativeCell3034_sign

private theorem derivativeNode151_8_52 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨35381,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_9_104 derivativeNode151_9_105

private theorem derivativeNode151_8_53 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35381,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17691,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3035_eq derivativeCell3035_sign

private theorem derivativeNode151_7_26 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨17691,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_8_52 derivativeNode151_8_53

private theorem derivativeNode151_8_54 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17691,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨35383,51200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3036_eq derivativeCell3036_sign

private theorem derivativeNode151_8_55 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨35383,51200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3037_eq derivativeCell3037_sign

private theorem derivativeNode151_7_27 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17691,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_8_54 derivativeNode151_8_55

private theorem derivativeNode151_6_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1769,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_7_26 derivativeNode151_7_27

private theorem derivativeNode151_5_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_6_12 derivativeNode151_6_13

private theorem derivativeNode151_8_56 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7077,10240,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3038_eq derivativeCell3038_sign

private theorem derivativeNode151_8_57 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7077,10240,by decide,by decide⟩ : ℚ):ℝ) ((⟨17693,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3039_eq derivativeCell3039_sign

private theorem derivativeNode151_7_28 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨17693,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_8_56 derivativeNode151_8_57

private theorem derivativeNode151_7_29 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17693,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨8847,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3040_eq derivativeCell3040_sign

private theorem derivativeNode151_6_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨8847,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_7_28 derivativeNode151_7_29

private theorem derivativeNode151_7_30 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8847,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3539,5120,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3041_eq derivativeCell3041_sign

private theorem derivativeNode151_7_31 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3539,5120,by decide,by decide⟩ : ℚ):ℝ) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3042_eq derivativeCell3042_sign

private theorem derivativeNode151_6_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨8847,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_7_30 derivativeNode151_7_31

private theorem derivativeNode151_5_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4423,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_6_14 derivativeNode151_6_15

private theorem derivativeNode151_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode151_5_6 derivativeNode151_5_7

theorem derivativeRegion151 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2211,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨553,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode151_4_3

end Frankl.CertificateFeature
