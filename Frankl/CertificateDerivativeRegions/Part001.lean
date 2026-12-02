import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeCells.Part038
import Frankl.CertificateDerivativeCells.Part039
import Frankl.CertificateDerivativeCells.Part040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode8_7_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨129,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2447_eq derivativeCell2447_sign

private theorem derivativeNode8_7_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨129,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2448_eq derivativeCell2448_sign

private theorem derivativeNode8_6_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_7_0 derivativeNode8_7_1

private theorem derivativeNode8_7_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨131,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2449_eq derivativeCell2449_sign

private theorem derivativeNode8_7_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨131,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2450_eq derivativeCell2450_sign

private theorem derivativeNode8_6_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_7_2 derivativeNode8_7_3

private theorem derivativeNode8_5_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_0 derivativeNode8_6_1

private theorem derivativeNode8_7_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨133,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2451_eq derivativeCell2451_sign

private theorem derivativeNode8_7_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨133,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨67,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2452_eq derivativeCell2452_sign

private theorem derivativeNode8_6_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨67,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_7_4 derivativeNode8_7_5

private theorem derivativeNode8_7_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨67,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,5120,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2453_eq derivativeCell2453_sign

private theorem derivativeNode8_7_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,5120,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2454_eq derivativeCell2454_sign

private theorem derivativeNode8_6_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨67,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_7_6 derivativeNode8_7_7

private theorem derivativeNode8_5_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_2 derivativeNode8_6_3

private theorem derivativeNode8_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_0 derivativeNode8_5_1

private theorem derivativeNode8_7_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨137,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2455_eq derivativeCell2455_sign

private theorem derivativeNode8_7_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨137,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2456_eq derivativeCell2456_sign

private theorem derivativeNode8_6_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_7_8 derivativeNode8_7_9

private theorem derivativeNode8_7_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2457_eq derivativeCell2457_sign

private theorem derivativeNode8_7_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨139,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2458_eq derivativeCell2458_sign

private theorem derivativeNode8_6_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_7_10 derivativeNode8_7_11

private theorem derivativeNode8_5_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_4 derivativeNode8_6_5

private theorem derivativeNode8_7_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,25600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2459_eq derivativeCell2459_sign

private theorem derivativeNode8_7_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2460_eq derivativeCell2460_sign

private theorem derivativeNode8_6_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_7_12 derivativeNode8_7_13

private theorem derivativeNode8_6_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨71,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2461_eq derivativeCell2461_sign

private theorem derivativeNode8_5_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_6 derivativeNode8_6_7

private theorem derivativeNode8_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_2 derivativeNode8_5_3

private theorem derivativeNode8_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_4_0 derivativeNode8_4_1

private theorem derivativeNode8_6_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨73,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2462_eq derivativeCell2462_sign

private theorem derivativeNode8_6_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨73,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2463_eq derivativeCell2463_sign

private theorem derivativeNode8_5_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_8 derivativeNode8_6_9

private theorem derivativeNode8_6_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,512,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2464_eq derivativeCell2464_sign

private theorem derivativeNode8_6_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,512,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2465_eq derivativeCell2465_sign

private theorem derivativeNode8_5_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_10 derivativeNode8_6_11

private theorem derivativeNode8_4_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_4 derivativeNode8_5_5

private theorem derivativeNode8_6_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨77,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2466_eq derivativeCell2466_sign

private theorem derivativeNode8_6_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨77,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2467_eq derivativeCell2467_sign

private theorem derivativeNode8_5_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_12 derivativeNode8_6_13

private theorem derivativeNode8_6_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2468_eq derivativeCell2468_sign

private theorem derivativeNode8_6_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨79,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2469_eq derivativeCell2469_sign

private theorem derivativeNode8_5_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_14 derivativeNode8_6_15

private theorem derivativeNode8_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_6 derivativeNode8_5_7

private theorem derivativeNode8_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_4_2 derivativeNode8_4_3

private theorem derivativeNode8_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_3_0 derivativeNode8_3_1

private theorem derivativeNode8_6_16 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨81,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2470_eq derivativeCell2470_sign

private theorem derivativeNode8_6_17 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨81,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2471_eq derivativeCell2471_sign

private theorem derivativeNode8_5_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_16 derivativeNode8_6_17

private theorem derivativeNode8_6_18 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨83,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2472_eq derivativeCell2472_sign

private theorem derivativeNode8_6_19 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨83,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2473_eq derivativeCell2473_sign

private theorem derivativeNode8_5_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_18 derivativeNode8_6_19

private theorem derivativeNode8_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_8 derivativeNode8_5_9

private theorem derivativeNode8_6_20 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2474_eq derivativeCell2474_sign

private theorem derivativeNode8_6_21 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2475_eq derivativeCell2475_sign

private theorem derivativeNode8_5_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_20 derivativeNode8_6_21

private theorem derivativeNode8_6_22 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨87,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2476_eq derivativeCell2476_sign

private theorem derivativeNode8_6_23 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨87,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2477_eq derivativeCell2477_sign

private theorem derivativeNode8_5_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_22 derivativeNode8_6_23

private theorem derivativeNode8_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_10 derivativeNode8_5_11

private theorem derivativeNode8_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_4_4 derivativeNode8_4_5

private theorem derivativeNode8_6_24 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨89,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2478_eq derivativeCell2478_sign

private theorem derivativeNode8_6_25 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨89,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2479_eq derivativeCell2479_sign

private theorem derivativeNode8_5_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_24 derivativeNode8_6_25

private theorem derivativeNode8_6_26 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨91,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2480_eq derivativeCell2480_sign

private theorem derivativeNode8_6_27 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨91,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2481_eq derivativeCell2481_sign

private theorem derivativeNode8_5_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_26 derivativeNode8_6_27

private theorem derivativeNode8_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_12 derivativeNode8_5_13

private theorem derivativeNode8_6_28 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨93,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2482_eq derivativeCell2482_sign

private theorem derivativeNode8_6_29 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨93,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2483_eq derivativeCell2483_sign

private theorem derivativeNode8_5_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_28 derivativeNode8_6_29

private theorem derivativeNode8_6_30 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2484_eq derivativeCell2484_sign

private theorem derivativeNode8_6_31 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2485_eq derivativeCell2485_sign

private theorem derivativeNode8_5_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_30 derivativeNode8_6_31

private theorem derivativeNode8_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_14 derivativeNode8_5_15

private theorem derivativeNode8_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_4_6 derivativeNode8_4_7

private theorem derivativeNode8_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_3_2 derivativeNode8_3_3

private theorem derivativeNode8_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_2_0 derivativeNode8_2_1

private theorem derivativeNode8_6_32 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨97,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2486_eq derivativeCell2486_sign

private theorem derivativeNode8_6_33 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨97,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2487_eq derivativeCell2487_sign

private theorem derivativeNode8_5_16 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_32 derivativeNode8_6_33

private theorem derivativeNode8_6_34 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨99,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2488_eq derivativeCell2488_sign

private theorem derivativeNode8_6_35 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨99,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,128,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2489_eq derivativeCell2489_sign

private theorem derivativeNode8_5_17 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,128,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_34 derivativeNode8_6_35

private theorem derivativeNode8_4_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,128,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_16 derivativeNode8_5_17

private theorem derivativeNode8_6_36 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,128,by decide,by decide⟩ : ℚ):ℝ) ((⟨101,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2490_eq derivativeCell2490_sign

private theorem derivativeNode8_6_37 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨101,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2491_eq derivativeCell2491_sign

private theorem derivativeNode8_5_18 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,128,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_36 derivativeNode8_6_37

private theorem derivativeNode8_6_38 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨103,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2492_eq derivativeCell2492_sign

private theorem derivativeNode8_6_39 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨103,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2493_eq derivativeCell2493_sign

private theorem derivativeNode8_5_19 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_38 derivativeNode8_6_39

private theorem derivativeNode8_4_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,128,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_18 derivativeNode8_5_19

private theorem derivativeNode8_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_4_8 derivativeNode8_4_9

private theorem derivativeNode8_6_40 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2494_eq derivativeCell2494_sign

private theorem derivativeNode8_6_41 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2495_eq derivativeCell2495_sign

private theorem derivativeNode8_5_20 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_40 derivativeNode8_6_41

private theorem derivativeNode8_6_42 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨107,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2496_eq derivativeCell2496_sign

private theorem derivativeNode8_6_43 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨107,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2497_eq derivativeCell2497_sign

private theorem derivativeNode8_5_21 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_6_42 derivativeNode8_6_43

private theorem derivativeNode8_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_20 derivativeNode8_5_21

private theorem derivativeNode8_5_22 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2498_eq derivativeCell2498_sign

private theorem derivativeNode8_5_23 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2499_eq derivativeCell2499_sign

private theorem derivativeNode8_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_22 derivativeNode8_5_23

private theorem derivativeNode8_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_4_10 derivativeNode8_4_11

private theorem derivativeNode8_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_3_4 derivativeNode8_3_5

private theorem derivativeNode8_5_24 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨57,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2500_eq derivativeCell2500_sign

private theorem derivativeNode8_5_25 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨57,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2501_eq derivativeCell2501_sign

private theorem derivativeNode8_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_24 derivativeNode8_5_25

private theorem derivativeNode8_5_26 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2502_eq derivativeCell2502_sign

private theorem derivativeNode8_5_27 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨59,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2503_eq derivativeCell2503_sign

private theorem derivativeNode8_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_26 derivativeNode8_5_27

private theorem derivativeNode8_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_4_12 derivativeNode8_4_13

private theorem derivativeNode8_5_28 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2504_eq derivativeCell2504_sign

private theorem derivativeNode8_5_29 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨61,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2505_eq derivativeCell2505_sign

private theorem derivativeNode8_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_28 derivativeNode8_5_29

private theorem derivativeNode8_5_30 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨63,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2506_eq derivativeCell2506_sign

private theorem derivativeNode8_5_31 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨63,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2507_eq derivativeCell2507_sign

private theorem derivativeNode8_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_5_30 derivativeNode8_5_31

private theorem derivativeNode8_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_4_14 derivativeNode8_4_15

private theorem derivativeNode8_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_3_6 derivativeNode8_3_7

private theorem derivativeNode8_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_2_2 derivativeNode8_2_3

private theorem derivativeNode8_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode8_1_0 derivativeNode8_1_1

theorem derivativeRegion8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode8_0_0

private theorem derivativeNode9_5_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2508_eq derivativeCell2508_sign

private theorem derivativeNode9_5_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2509_eq derivativeCell2509_sign

private theorem derivativeNode9_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_5_0 derivativeNode9_5_1

private theorem derivativeNode9_5_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨67,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2510_eq derivativeCell2510_sign

private theorem derivativeNode9_5_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨67,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2511_eq derivativeCell2511_sign

private theorem derivativeNode9_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_5_2 derivativeNode9_5_3

private theorem derivativeNode9_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_4_0 derivativeNode9_4_1

private theorem derivativeNode9_5_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2512_eq derivativeCell2512_sign

private theorem derivativeNode9_5_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2513_eq derivativeCell2513_sign

private theorem derivativeNode9_4_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_5_4 derivativeNode9_5_5

private theorem derivativeNode9_5_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2514_eq derivativeCell2514_sign

private theorem derivativeNode9_5_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨71,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2515_eq derivativeCell2515_sign

private theorem derivativeNode9_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_5_6 derivativeNode9_5_7

private theorem derivativeNode9_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_4_2 derivativeNode9_4_3

private theorem derivativeNode9_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_3_0 derivativeNode9_3_1

private theorem derivativeNode9_5_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨73,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2516_eq derivativeCell2516_sign

private theorem derivativeNode9_5_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨73,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2517_eq derivativeCell2517_sign

private theorem derivativeNode9_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_5_8 derivativeNode9_5_9

private theorem derivativeNode9_5_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,256,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2518_eq derivativeCell2518_sign

private theorem derivativeNode9_5_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,256,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2519_eq derivativeCell2519_sign

private theorem derivativeNode9_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_5_10 derivativeNode9_5_11

private theorem derivativeNode9_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_4_4 derivativeNode9_4_5

private theorem derivativeNode9_5_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨77,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2520_eq derivativeCell2520_sign

private theorem derivativeNode9_5_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨77,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2521_eq derivativeCell2521_sign

private theorem derivativeNode9_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_5_12 derivativeNode9_5_13

private theorem derivativeNode9_5_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2522_eq derivativeCell2522_sign

private theorem derivativeNode9_5_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨79,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2523_eq derivativeCell2523_sign

private theorem derivativeNode9_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_5_14 derivativeNode9_5_15

private theorem derivativeNode9_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_4_6 derivativeNode9_4_7

private theorem derivativeNode9_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_3_2 derivativeNode9_3_3

private theorem derivativeNode9_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_2_0 derivativeNode9_2_1

private theorem derivativeNode9_5_16 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨81,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2524_eq derivativeCell2524_sign

private theorem derivativeNode9_5_17 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨81,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2525_eq derivativeCell2525_sign

private theorem derivativeNode9_4_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_5_16 derivativeNode9_5_17

private theorem derivativeNode9_4_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2526_eq derivativeCell2526_sign

private theorem derivativeNode9_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_4_8 derivativeNode9_4_9

private theorem derivativeNode9_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2527_eq derivativeCell2527_sign

private theorem derivativeNode9_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2528_eq derivativeCell2528_sign

private theorem derivativeNode9_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_4_10 derivativeNode9_4_11

private theorem derivativeNode9_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_3_4 derivativeNode9_3_5

private theorem derivativeNode9_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2529_eq derivativeCell2529_sign

private theorem derivativeNode9_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2530_eq derivativeCell2530_sign

private theorem derivativeNode9_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_4_12 derivativeNode9_4_13

private theorem derivativeNode9_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2531_eq derivativeCell2531_sign

private theorem derivativeNode9_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2532_eq derivativeCell2532_sign

private theorem derivativeNode9_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_4_14 derivativeNode9_4_15

private theorem derivativeNode9_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_3_6 derivativeNode9_3_7

private theorem derivativeNode9_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_2_2 derivativeNode9_2_3

private theorem derivativeNode9_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode9_1_0 derivativeNode9_1_1

theorem derivativeRegion9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode9_0_0

private theorem derivativeNode10_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2533_eq derivativeCell2533_sign

private theorem derivativeNode10_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,64,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2534_eq derivativeCell2534_sign

private theorem derivativeNode10_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,64,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_4_0 derivativeNode10_4_1

private theorem derivativeNode10_4_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,64,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2535_eq derivativeCell2535_sign

private theorem derivativeNode10_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2536_eq derivativeCell2536_sign

private theorem derivativeNode10_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,64,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_4_2 derivativeNode10_4_3

private theorem derivativeNode10_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_3_0 derivativeNode10_3_1

private theorem derivativeNode10_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2537_eq derivativeCell2537_sign

private theorem derivativeNode10_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2538_eq derivativeCell2538_sign

private theorem derivativeNode10_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_4_4 derivativeNode10_4_5

private theorem derivativeNode10_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2539_eq derivativeCell2539_sign

private theorem derivativeNode10_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2540_eq derivativeCell2540_sign

private theorem derivativeNode10_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_4_6 derivativeNode10_4_7

private theorem derivativeNode10_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_3_2 derivativeNode10_3_3

private theorem derivativeNode10_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_2_0 derivativeNode10_2_1

private theorem derivativeNode10_4_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨57,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2541_eq derivativeCell2541_sign

private theorem derivativeNode10_4_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨57,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2542_eq derivativeCell2542_sign

private theorem derivativeNode10_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_4_8 derivativeNode10_4_9

private theorem derivativeNode10_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2543_eq derivativeCell2543_sign

private theorem derivativeNode10_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨59,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2544_eq derivativeCell2544_sign

private theorem derivativeNode10_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_4_10 derivativeNode10_4_11

private theorem derivativeNode10_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_3_4 derivativeNode10_3_5

private theorem derivativeNode10_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2545_eq derivativeCell2545_sign

private theorem derivativeNode10_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨61,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2546_eq derivativeCell2546_sign

private theorem derivativeNode10_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_4_12 derivativeNode10_4_13

private theorem derivativeNode10_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨63,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2547_eq derivativeCell2547_sign

private theorem derivativeNode10_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨63,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2548_eq derivativeCell2548_sign

private theorem derivativeNode10_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_4_14 derivativeNode10_4_15

private theorem derivativeNode10_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_3_6 derivativeNode10_3_7

private theorem derivativeNode10_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_2_2 derivativeNode10_2_3

private theorem derivativeNode10_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode10_1_0 derivativeNode10_1_1

theorem derivativeRegion10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode10_0_0

private theorem derivativeNode11_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2549_eq derivativeCell2549_sign

private theorem derivativeNode11_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2550_eq derivativeCell2550_sign

private theorem derivativeNode11_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode11_4_0 derivativeNode11_4_1

private theorem derivativeNode11_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2551_eq derivativeCell2551_sign

private theorem derivativeNode11_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode11_3_0 derivativeNode11_3_1

private theorem derivativeNode11_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2552_eq derivativeCell2552_sign

private theorem derivativeNode11_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2553_eq derivativeCell2553_sign

private theorem derivativeNode11_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode11_3_2 derivativeNode11_3_3

private theorem derivativeNode11_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode11_2_0 derivativeNode11_2_1

private theorem derivativeNode11_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2554_eq derivativeCell2554_sign

private theorem derivativeNode11_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2555_eq derivativeCell2555_sign

private theorem derivativeNode11_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode11_3_4 derivativeNode11_3_5

private theorem derivativeNode11_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2556_eq derivativeCell2556_sign

private theorem derivativeNode11_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2557_eq derivativeCell2557_sign

private theorem derivativeNode11_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode11_3_6 derivativeNode11_3_7

private theorem derivativeNode11_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode11_2_2 derivativeNode11_2_3

private theorem derivativeNode11_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode11_1_0 derivativeNode11_1_1

theorem derivativeRegion11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode11_0_0

private theorem derivativeNode12_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2558_eq derivativeCell2558_sign

private theorem derivativeNode12_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2559_eq derivativeCell2559_sign

private theorem derivativeNode12_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode12_3_0 derivativeNode12_3_1

private theorem derivativeNode12_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2560_eq derivativeCell2560_sign

private theorem derivativeNode12_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2561_eq derivativeCell2561_sign

private theorem derivativeNode12_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode12_3_2 derivativeNode12_3_3

private theorem derivativeNode12_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode12_2_0 derivativeNode12_2_1

private theorem derivativeNode12_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2562_eq derivativeCell2562_sign

private theorem derivativeNode12_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2563_eq derivativeCell2563_sign

private theorem derivativeNode12_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode12_3_4 derivativeNode12_3_5

private theorem derivativeNode12_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2564_eq derivativeCell2564_sign

private theorem derivativeNode12_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2565_eq derivativeCell2565_sign

private theorem derivativeNode12_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode12_3_6 derivativeNode12_3_7

private theorem derivativeNode12_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode12_2_2 derivativeNode12_2_3

private theorem derivativeNode12_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode12_1_0 derivativeNode12_1_1

theorem derivativeRegion12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode12_0_0

private theorem derivativeNode13_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2566_eq derivativeCell2566_sign

private theorem derivativeNode13_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,32,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2567_eq derivativeCell2567_sign

private theorem derivativeNode13_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,32,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode13_3_0 derivativeNode13_3_1

private theorem derivativeNode13_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,32,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2568_eq derivativeCell2568_sign

private theorem derivativeNode13_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2569_eq derivativeCell2569_sign

private theorem derivativeNode13_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,32,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode13_3_2 derivativeNode13_3_3

private theorem derivativeNode13_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode13_2_0 derivativeNode13_2_1

private theorem derivativeNode13_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2570_eq derivativeCell2570_sign

private theorem derivativeNode13_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2571_eq derivativeCell2571_sign

private theorem derivativeNode13_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode13_3_4 derivativeNode13_3_5

private theorem derivativeNode13_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2572_eq derivativeCell2572_sign

private theorem derivativeNode13_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode13_2_2 derivativeNode13_2_3

private theorem derivativeNode13_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode13_1_0 derivativeNode13_1_1

theorem derivativeRegion13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode13_0_0

private theorem derivativeNode14_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2573_eq derivativeCell2573_sign

private theorem derivativeNode14_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2574_eq derivativeCell2574_sign

private theorem derivativeNode14_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode14_2_0 derivativeNode14_2_1

private theorem derivativeNode14_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2575_eq derivativeCell2575_sign

private theorem derivativeNode14_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2576_eq derivativeCell2576_sign

private theorem derivativeNode14_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨3,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode14_2_2 derivativeNode14_2_3

private theorem derivativeNode14_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode14_1_0 derivativeNode14_1_1

theorem derivativeRegion14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode14_0_0

private theorem derivativeNode15_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2577_eq derivativeCell2577_sign

private theorem derivativeNode15_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2578_eq derivativeCell2578_sign

private theorem derivativeNode15_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode15_2_0 derivativeNode15_2_1

private theorem derivativeNode15_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2579_eq derivativeCell2579_sign

private theorem derivativeNode15_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2580_eq derivativeCell2580_sign

private theorem derivativeNode15_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode15_2_2 derivativeNode15_2_3

private theorem derivativeNode15_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode15_1_0 derivativeNode15_1_1

theorem derivativeRegion15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode15_0_0

end Frankl.CertificateFeature
