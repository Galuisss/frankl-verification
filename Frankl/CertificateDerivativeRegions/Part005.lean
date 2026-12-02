import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part003
import Frankl.CertificateDerivativeCells.Part041
import Frankl.CertificateDerivativeCells.Part042
import Frankl.CertificateDerivativeCells.Part043
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode40_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨53,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2652_eq derivativeCell2652_sign

private theorem derivativeNode40_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨53,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨133,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2653_eq derivativeCell2653_sign

private theorem derivativeNode40_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨133,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode40_3_0 derivativeNode40_3_1

private theorem derivativeNode40_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨133,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨267,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2654_eq derivativeCell2654_sign

private theorem derivativeNode40_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨267,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨67,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2655_eq derivativeCell2655_sign

private theorem derivativeNode40_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨133,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨67,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode40_3_2 derivativeNode40_3_3

private theorem derivativeNode40_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨67,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode40_2_0 derivativeNode40_2_1

private theorem derivativeNode40_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨67,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨269,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2656_eq derivativeCell2656_sign

private theorem derivativeNode40_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨269,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2657_eq derivativeCell2657_sign

private theorem derivativeNode40_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨67,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨27,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode40_3_4 derivativeNode40_3_5

private theorem derivativeNode40_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨271,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2658_eq derivativeCell2658_sign

private theorem derivativeNode40_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨271,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2659_eq derivativeCell2659_sign

private theorem derivativeNode40_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨27,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode40_3_6 derivativeNode40_3_7

private theorem derivativeNode40_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨67,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode40_2_2 derivativeNode40_2_3

private theorem derivativeNode40_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode40_1_0 derivativeNode40_1_1

theorem derivativeRegion40 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode40_0_0

private theorem derivativeNode41_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨273,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2660_eq derivativeCell2660_sign

private theorem derivativeNode41_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨273,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨137,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2661_eq derivativeCell2661_sign

private theorem derivativeNode41_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨137,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode41_3_0 derivativeNode41_3_1

private theorem derivativeNode41_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨137,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,64,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2662_eq derivativeCell2662_sign

private theorem derivativeNode41_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,64,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2663_eq derivativeCell2663_sign

private theorem derivativeNode41_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨137,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode41_3_2 derivativeNode41_3_3

private theorem derivativeNode41_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode41_2_0 derivativeNode41_2_1

private theorem derivativeNode41_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨277,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2664_eq derivativeCell2664_sign

private theorem derivativeNode41_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨277,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2665_eq derivativeCell2665_sign

private theorem derivativeNode41_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨139,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode41_3_4 derivativeNode41_3_5

private theorem derivativeNode41_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨139,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨279,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2666_eq derivativeCell2666_sign

private theorem derivativeNode41_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨279,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2667_eq derivativeCell2667_sign

private theorem derivativeNode41_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨139,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode41_3_6 derivativeNode41_3_7

private theorem derivativeNode41_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨69,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode41_2_2 derivativeNode41_2_3

private theorem derivativeNode41_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode41_1_0 derivativeNode41_1_1

theorem derivativeRegion41 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode41_0_0

private theorem derivativeNode42_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨281,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2668_eq derivativeCell2668_sign

private theorem derivativeNode42_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨281,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2669_eq derivativeCell2669_sign

private theorem derivativeNode42_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_3_0 derivativeNode42_3_1

private theorem derivativeNode42_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨283,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2670_eq derivativeCell2670_sign

private theorem derivativeNode42_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨283,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2671_eq derivativeCell2671_sign

private theorem derivativeNode42_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨141,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_3_2 derivativeNode42_3_3

private theorem derivativeNode42_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_2_0 derivativeNode42_2_1

private theorem derivativeNode42_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨71,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨57,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2672_eq derivativeCell2672_sign

private theorem derivativeNode42_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨57,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨571,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2673_eq derivativeCell2673_sign

private theorem derivativeNode42_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨571,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨143,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2674_eq derivativeCell2674_sign

private theorem derivativeNode42_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨57,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨143,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_4_10 derivativeNode42_4_11

private theorem derivativeNode42_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨71,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨143,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_3_4 derivativeNode42_3_5

private theorem derivativeNode42_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨143,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨573,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2675_eq derivativeCell2675_sign

private theorem derivativeNode42_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨573,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨287,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2676_eq derivativeCell2676_sign

private theorem derivativeNode42_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨143,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨287,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_4_12 derivativeNode42_4_13

private theorem derivativeNode42_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨287,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,128,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2677_eq derivativeCell2677_sign

private theorem derivativeNode42_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,128,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2678_eq derivativeCell2678_sign

private theorem derivativeNode42_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨287,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_4_14 derivativeNode42_4_15

private theorem derivativeNode42_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨143,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_3_6 derivativeNode42_3_7

private theorem derivativeNode42_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨71,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_2_2 derivativeNode42_2_3

private theorem derivativeNode42_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode42_1_0 derivativeNode42_1_1

theorem derivativeRegion42 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode42_0_0

private theorem derivativeNode43_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨577,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2679_eq derivativeCell2679_sign

private theorem derivativeNode43_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨577,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨289,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2680_eq derivativeCell2680_sign

private theorem derivativeNode43_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨289,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_4_0 derivativeNode43_4_1

private theorem derivativeNode43_4_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨289,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨579,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2681_eq derivativeCell2681_sign

private theorem derivativeNode43_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨579,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2682_eq derivativeCell2682_sign

private theorem derivativeNode43_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨289,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_4_2 derivativeNode43_4_3

private theorem derivativeNode43_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨29,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_3_0 derivativeNode43_3_1

private theorem derivativeNode43_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨581,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2683_eq derivativeCell2683_sign

private theorem derivativeNode43_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨581,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨291,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2684_eq derivativeCell2684_sign

private theorem derivativeNode43_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨291,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_4_4 derivativeNode43_4_5

private theorem derivativeNode43_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨291,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨583,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2685_eq derivativeCell2685_sign

private theorem derivativeNode43_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨583,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨73,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2686_eq derivativeCell2686_sign

private theorem derivativeNode43_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨291,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨73,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_4_6 derivativeNode43_4_7

private theorem derivativeNode43_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨29,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨73,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_3_2 derivativeNode43_3_3

private theorem derivativeNode43_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨73,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_2_0 derivativeNode43_2_1

private theorem derivativeNode43_4_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨73,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨117,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2687_eq derivativeCell2687_sign

private theorem derivativeNode43_4_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨117,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨293,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2688_eq derivativeCell2688_sign

private theorem derivativeNode43_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨73,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨293,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_4_8 derivativeNode43_4_9

private theorem derivativeNode43_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨293,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨587,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2689_eq derivativeCell2689_sign

private theorem derivativeNode43_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨587,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨147,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2690_eq derivativeCell2690_sign

private theorem derivativeNode43_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨293,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨147,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_4_10 derivativeNode43_4_11

private theorem derivativeNode43_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨73,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨147,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_3_4 derivativeNode43_3_5

private theorem derivativeNode43_5_24 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨147,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1177,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2691_eq derivativeCell2691_sign

private theorem derivativeNode43_5_25 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1177,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨589,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2692_eq derivativeCell2692_sign

private theorem derivativeNode43_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨147,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨589,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_5_24 derivativeNode43_5_25

private theorem derivativeNode43_5_26 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨589,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1179,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2693_eq derivativeCell2693_sign

private theorem derivativeNode43_5_27 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1179,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2694_eq derivativeCell2694_sign

private theorem derivativeNode43_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨589,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_5_26 derivativeNode43_5_27

private theorem derivativeNode43_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨147,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨59,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_4_12 derivativeNode43_4_13

private theorem derivativeNode43_5_28 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨59,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨1181,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2695_eq derivativeCell2695_sign

private theorem derivativeNode43_5_29 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1181,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨591,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2696_eq derivativeCell2696_sign

private theorem derivativeNode43_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨59,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨591,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_5_28 derivativeNode43_5_29

private theorem derivativeNode43_5_30 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨591,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1183,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2697_eq derivativeCell2697_sign

private theorem derivativeNode43_5_31 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1183,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2698_eq derivativeCell2698_sign

private theorem derivativeNode43_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨591,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_5_30 derivativeNode43_5_31

private theorem derivativeNode43_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨59,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_4_14 derivativeNode43_4_15

private theorem derivativeNode43_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨147,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_3_6 derivativeNode43_3_7

private theorem derivativeNode43_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨73,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_2_2 derivativeNode43_2_3

private theorem derivativeNode43_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode43_1_0 derivativeNode43_1_1

theorem derivativeRegion43 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode43_0_0

private theorem derivativeNode44_5_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨237,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2699_eq derivativeCell2699_sign

private theorem derivativeNode44_5_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨237,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨593,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2700_eq derivativeCell2700_sign

private theorem derivativeNode44_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨593,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_5_0 derivativeNode44_5_1

private theorem derivativeNode44_5_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨593,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1187,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2701_eq derivativeCell2701_sign

private theorem derivativeNode44_5_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1187,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨297,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2702_eq derivativeCell2702_sign

private theorem derivativeNode44_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨593,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨297,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_5_2 derivativeNode44_5_3

private theorem derivativeNode44_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨297,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_4_0 derivativeNode44_4_1

private theorem derivativeNode44_5_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨297,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1189,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2703_eq derivativeCell2703_sign

private theorem derivativeNode44_5_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1189,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨119,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2704_eq derivativeCell2704_sign

private theorem derivativeNode44_4_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨297,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨119,640,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_5_4 derivativeNode44_5_5

private theorem derivativeNode44_5_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨119,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨1191,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2705_eq derivativeCell2705_sign

private theorem derivativeNode44_5_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1191,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨149,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2706_eq derivativeCell2706_sign

private theorem derivativeNode44_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨119,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨149,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_5_6 derivativeNode44_5_7

private theorem derivativeNode44_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨297,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨149,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_4_2 derivativeNode44_4_3

private theorem derivativeNode44_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨149,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_3_0 derivativeNode44_3_1

private theorem derivativeNode44_5_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨149,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1193,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2707_eq derivativeCell2707_sign

private theorem derivativeNode44_5_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1193,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨597,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2708_eq derivativeCell2708_sign

private theorem derivativeNode44_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨149,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨597,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_5_8 derivativeNode44_5_9

private theorem derivativeNode44_6_20 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨597,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨2389,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2709_eq derivativeCell2709_sign

private theorem derivativeNode44_6_21 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2389,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨239,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2710_eq derivativeCell2710_sign

private theorem derivativeNode44_5_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨597,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨239,1280,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_6_20 derivativeNode44_6_21

private theorem derivativeNode44_6_22 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨239,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨2391,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2711_eq derivativeCell2711_sign

private theorem derivativeNode44_6_23 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2391,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨299,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2712_eq derivativeCell2712_sign

private theorem derivativeNode44_5_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨239,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨299,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_6_22 derivativeNode44_6_23

private theorem derivativeNode44_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨597,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨299,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_5_10 derivativeNode44_5_11

private theorem derivativeNode44_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨149,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨299,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_4_4 derivativeNode44_4_5

private theorem derivativeNode44_6_24 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨299,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2393,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2713_eq derivativeCell2713_sign

private theorem derivativeNode44_6_25 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2393,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1197,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2714_eq derivativeCell2714_sign

private theorem derivativeNode44_5_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨299,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1197,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_6_24 derivativeNode44_6_25

private theorem derivativeNode44_6_26 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1197,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨479,2560,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2715_eq derivativeCell2715_sign

private theorem derivativeNode44_6_27 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨479,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨599,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2716_eq derivativeCell2716_sign

private theorem derivativeNode44_5_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1197,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨599,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_6_26 derivativeNode44_6_27

private theorem derivativeNode44_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨299,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨599,3200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_5_12 derivativeNode44_5_13

private theorem derivativeNode44_6_28 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨599,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨2397,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2717_eq derivativeCell2717_sign

private theorem derivativeNode44_6_29 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2397,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1199,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2718_eq derivativeCell2718_sign

private theorem derivativeNode44_5_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨599,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1199,6400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_6_28 derivativeNode44_6_29

private theorem derivativeNode44_6_30 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1199,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2399,12800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2719_eq derivativeCell2719_sign

private theorem derivativeNode44_6_31 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2399,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2720_eq derivativeCell2720_sign

private theorem derivativeNode44_5_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1199,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_6_30 derivativeNode44_6_31

private theorem derivativeNode44_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨599,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_5_14 derivativeNode44_5_15

private theorem derivativeNode44_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨299,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_4_6 derivativeNode44_4_7

private theorem derivativeNode44_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨149,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_3_2 derivativeNode44_3_3

private theorem derivativeNode44_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode44_2_0 derivativeNode44_2_1

theorem derivativeRegion44 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨37,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨3,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode44_1_0

private theorem derivativeNode45_7_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨973,5120,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2721_eq derivativeCell2721_sign

private theorem derivativeNode45_7_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨973,5120,by decide,by decide⟩ : ℚ):ℝ) ((⟨2433,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2722_eq derivativeCell2722_sign

private theorem derivativeNode45_6_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨2433,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_7_0 derivativeNode45_7_1

private theorem derivativeNode45_7_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2433,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4867,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2723_eq derivativeCell2723_sign

private theorem derivativeNode45_7_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4867,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1217,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2724_eq derivativeCell2724_sign

private theorem derivativeNode45_6_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2433,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1217,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_7_2 derivativeNode45_7_3

private theorem derivativeNode45_5_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨1217,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_0 derivativeNode45_6_1

private theorem derivativeNode45_7_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1217,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨4869,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2725_eq derivativeCell2725_sign

private theorem derivativeNode45_7_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4869,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨487,2560,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2726_eq derivativeCell2726_sign

private theorem derivativeNode45_6_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1217,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨487,2560,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_7_4 derivativeNode45_7_5

private theorem derivativeNode45_7_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨487,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨4871,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2727_eq derivativeCell2727_sign

private theorem derivativeNode45_7_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4871,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨609,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2728_eq derivativeCell2728_sign

private theorem derivativeNode45_6_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨487,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨609,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_7_6 derivativeNode45_7_7

private theorem derivativeNode45_5_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1217,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨609,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_2 derivativeNode45_6_3

private theorem derivativeNode45_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨609,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_0 derivativeNode45_5_1

private theorem derivativeNode45_7_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨609,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨4873,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2729_eq derivativeCell2729_sign

private theorem derivativeNode45_7_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4873,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2437,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2730_eq derivativeCell2730_sign

private theorem derivativeNode45_6_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨609,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨2437,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_7_8 derivativeNode45_7_9

private theorem derivativeNode45_7_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2437,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨195,1024,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2731_eq derivativeCell2731_sign

private theorem derivativeNode45_7_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨195,1024,by decide,by decide⟩ : ℚ):ℝ) ((⟨1219,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2732_eq derivativeCell2732_sign

private theorem derivativeNode45_6_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2437,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1219,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_7_10 derivativeNode45_7_11

private theorem derivativeNode45_5_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨609,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1219,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_4 derivativeNode45_6_5

private theorem derivativeNode45_7_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1219,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨4877,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2733_eq derivativeCell2733_sign

private theorem derivativeNode45_7_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4877,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2439,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2734_eq derivativeCell2734_sign

private theorem derivativeNode45_6_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1219,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2439,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_7_12 derivativeNode45_7_13

private theorem derivativeNode45_7_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2439,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨4879,25600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2735_eq derivativeCell2735_sign

private theorem derivativeNode45_7_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨4879,25600,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2736_eq derivativeCell2736_sign

private theorem derivativeNode45_6_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2439,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_7_14 derivativeNode45_7_15

private theorem derivativeNode45_5_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1219,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_6 derivativeNode45_6_7

private theorem derivativeNode45_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨609,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_2 derivativeNode45_5_3

private theorem derivativeNode45_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨61,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_4_0 derivativeNode45_4_1

private theorem derivativeNode45_6_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨61,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨2441,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2737_eq derivativeCell2737_sign

private theorem derivativeNode45_6_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2441,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1221,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2738_eq derivativeCell2738_sign

private theorem derivativeNode45_5_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨61,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨1221,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_8 derivativeNode45_6_9

private theorem derivativeNode45_6_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1221,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2443,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2739_eq derivativeCell2739_sign

private theorem derivativeNode45_6_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2443,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨611,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2740_eq derivativeCell2740_sign

private theorem derivativeNode45_5_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1221,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨611,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_10 derivativeNode45_6_11

private theorem derivativeNode45_4_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨61,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨611,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_4 derivativeNode45_5_5

private theorem derivativeNode45_6_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨611,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨489,2560,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2741_eq derivativeCell2741_sign

private theorem derivativeNode45_6_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨489,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨1223,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2742_eq derivativeCell2742_sign

private theorem derivativeNode45_5_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨611,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1223,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_12 derivativeNode45_6_13

private theorem derivativeNode45_6_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1223,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨2447,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2743_eq derivativeCell2743_sign

private theorem derivativeNode45_6_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2447,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2744_eq derivativeCell2744_sign

private theorem derivativeNode45_5_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1223,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_14 derivativeNode45_6_15

private theorem derivativeNode45_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨611,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_6 derivativeNode45_5_7

private theorem derivativeNode45_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨61,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_4_2 derivativeNode45_4_3

private theorem derivativeNode45_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_3_0 derivativeNode45_3_1

private theorem derivativeNode45_6_16 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨2449,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2745_eq derivativeCell2745_sign

private theorem derivativeNode45_6_17 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2449,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,256,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2746_eq derivativeCell2746_sign

private theorem derivativeNode45_5_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,256,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_16 derivativeNode45_6_17

private theorem derivativeNode45_6_18 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,256,by decide,by decide⟩ : ℚ):ℝ) ((⟨2451,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2747_eq derivativeCell2747_sign

private theorem derivativeNode45_6_19 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2451,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨613,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2748_eq derivativeCell2748_sign

private theorem derivativeNode45_5_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,256,by decide,by decide⟩ : ℚ):ℝ) ((⟨613,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_18 derivativeNode45_6_19

private theorem derivativeNode45_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨613,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_8 derivativeNode45_5_9

private theorem derivativeNode45_6_20 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨613,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨2453,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2749_eq derivativeCell2749_sign

private theorem derivativeNode45_6_21 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2453,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1227,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2750_eq derivativeCell2750_sign

private theorem derivativeNode45_5_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨613,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1227,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_20 derivativeNode45_6_21

private theorem derivativeNode45_6_22 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1227,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨491,2560,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2751_eq derivativeCell2751_sign

private theorem derivativeNode45_6_23 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨491,2560,by decide,by decide⟩ : ℚ):ℝ) ((⟨307,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2752_eq derivativeCell2752_sign

private theorem derivativeNode45_5_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1227,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨307,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_22 derivativeNode45_6_23

private theorem derivativeNode45_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨613,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨307,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_10 derivativeNode45_5_11

private theorem derivativeNode45_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨307,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_4_4 derivativeNode45_4_5

private theorem derivativeNode45_6_24 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨307,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨2457,12800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2753_eq derivativeCell2753_sign

private theorem derivativeNode45_6_25 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨2457,12800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1229,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2754_eq derivativeCell2754_sign

private theorem derivativeNode45_5_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨307,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1229,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_6_24 derivativeNode45_6_25

private theorem derivativeNode45_5_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1229,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨123,640,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2755_eq derivativeCell2755_sign

private theorem derivativeNode45_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨307,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨123,640,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_12 derivativeNode45_5_13

private theorem derivativeNode45_5_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨123,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨1231,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2756_eq derivativeCell2756_sign

private theorem derivativeNode45_5_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1231,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2757_eq derivativeCell2757_sign

private theorem derivativeNode45_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨123,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_14 derivativeNode45_5_15

private theorem derivativeNode45_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨307,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_4_6 derivativeNode45_4_7

private theorem derivativeNode45_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨153,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_3_2 derivativeNode45_3_3

private theorem derivativeNode45_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_2_0 derivativeNode45_2_1

private theorem derivativeNode45_5_16 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1233,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2758_eq derivativeCell2758_sign

private theorem derivativeNode45_5_17 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1233,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨617,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2759_eq derivativeCell2759_sign

private theorem derivativeNode45_4_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨617,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_16 derivativeNode45_5_17

private theorem derivativeNode45_5_18 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨617,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨247,1280,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2760_eq derivativeCell2760_sign

private theorem derivativeNode45_5_19 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨247,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨309,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2761_eq derivativeCell2761_sign

private theorem derivativeNode45_4_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨617,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨309,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_18 derivativeNode45_5_19

private theorem derivativeNode45_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨309,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_4_8 derivativeNode45_4_9

private theorem derivativeNode45_5_20 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨309,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1237,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2762_eq derivativeCell2762_sign

private theorem derivativeNode45_5_21 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1237,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨619,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2763_eq derivativeCell2763_sign

private theorem derivativeNode45_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨309,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨619,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_20 derivativeNode45_5_21

private theorem derivativeNode45_5_22 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨619,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1239,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2764_eq derivativeCell2764_sign

private theorem derivativeNode45_5_23 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1239,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2765_eq derivativeCell2765_sign

private theorem derivativeNode45_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨619,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_22 derivativeNode45_5_23

private theorem derivativeNode45_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨309,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_4_10 derivativeNode45_4_11

private theorem derivativeNode45_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_3_4 derivativeNode45_3_5

private theorem derivativeNode45_5_24 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨1241,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2766_eq derivativeCell2766_sign

private theorem derivativeNode45_5_25 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1241,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨621,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2767_eq derivativeCell2767_sign

private theorem derivativeNode45_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨621,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_24 derivativeNode45_5_25

private theorem derivativeNode45_5_26 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨621,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1243,6400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2768_eq derivativeCell2768_sign

private theorem derivativeNode45_5_27 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1243,6400,by decide,by decide⟩ : ℚ):ℝ) ((⟨311,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2769_eq derivativeCell2769_sign

private theorem derivativeNode45_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨621,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨311,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_26 derivativeNode45_5_27

private theorem derivativeNode45_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨311,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_4_12 derivativeNode45_4_13

private theorem derivativeNode45_5_28 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨311,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨249,1280,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2770_eq derivativeCell2770_sign

private theorem derivativeNode45_5_29 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨249,1280,by decide,by decide⟩ : ℚ):ℝ) ((⟨623,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2771_eq derivativeCell2771_sign

private theorem derivativeNode45_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨311,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨623,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_5_28 derivativeNode45_5_29

private theorem derivativeNode45_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨623,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2772_eq derivativeCell2772_sign

private theorem derivativeNode45_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨311,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_4_14 derivativeNode45_4_15

private theorem derivativeNode45_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨31,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_3_6 derivativeNode45_3_7

private theorem derivativeNode45_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨77,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_2_2 derivativeNode45_2_3

private theorem derivativeNode45_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode45_1_0 derivativeNode45_1_1

theorem derivativeRegion45 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode45_0_0

private theorem derivativeNode46_4_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨25,128,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2773_eq derivativeCell2773_sign

private theorem derivativeNode46_4_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨25,128,by decide,by decide⟩ : ℚ):ℝ) ((⟨313,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2774_eq derivativeCell2774_sign

private theorem derivativeNode46_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨313,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_4_0 derivativeNode46_4_1

private theorem derivativeNode46_4_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨313,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨627,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2775_eq derivativeCell2775_sign

private theorem derivativeNode46_4_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨627,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨157,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2776_eq derivativeCell2776_sign

private theorem derivativeNode46_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨313,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨157,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_4_2 derivativeNode46_4_3

private theorem derivativeNode46_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨157,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_3_0 derivativeNode46_3_1

private theorem derivativeNode46_4_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨157,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨629,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2777_eq derivativeCell2777_sign

private theorem derivativeNode46_4_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨629,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨63,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2778_eq derivativeCell2778_sign

private theorem derivativeNode46_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨157,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨63,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_4_4 derivativeNode46_4_5

private theorem derivativeNode46_4_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨63,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨631,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2779_eq derivativeCell2779_sign

private theorem derivativeNode46_4_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨631,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2780_eq derivativeCell2780_sign

private theorem derivativeNode46_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨63,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_4_6 derivativeNode46_4_7

private theorem derivativeNode46_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨157,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_3_2 derivativeNode46_3_3

private theorem derivativeNode46_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_2_0 derivativeNode46_2_1

private theorem derivativeNode46_4_8 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨79,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨633,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2781_eq derivativeCell2781_sign

private theorem derivativeNode46_4_9 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨633,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨317,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2782_eq derivativeCell2782_sign

private theorem derivativeNode46_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨79,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨317,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_4_8 derivativeNode46_4_9

private theorem derivativeNode46_4_10 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨317,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨127,640,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2783_eq derivativeCell2783_sign

private theorem derivativeNode46_4_11 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨127,640,by decide,by decide⟩ : ℚ):ℝ) ((⟨159,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2784_eq derivativeCell2784_sign

private theorem derivativeNode46_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨317,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨159,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_4_10 derivativeNode46_4_11

private theorem derivativeNode46_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨79,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨159,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_3_4 derivativeNode46_3_5

private theorem derivativeNode46_4_12 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨159,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨637,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2785_eq derivativeCell2785_sign

private theorem derivativeNode46_4_13 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨637,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨319,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2786_eq derivativeCell2786_sign

private theorem derivativeNode46_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨159,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨319,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_4_12 derivativeNode46_4_13

private theorem derivativeNode46_4_14 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨319,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨639,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2787_eq derivativeCell2787_sign

private theorem derivativeNode46_4_15 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨639,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2788_eq derivativeCell2788_sign

private theorem derivativeNode46_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨319,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_4_14 derivativeNode46_4_15

private theorem derivativeNode46_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨159,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_3_6 derivativeNode46_3_7

private theorem derivativeNode46_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨79,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_2_2 derivativeNode46_2_3

private theorem derivativeNode46_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode46_1_0 derivativeNode46_1_1

theorem derivativeRegion46 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨39,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode46_0_0

private theorem derivativeNode47_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) ((⟨321,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2789_eq derivativeCell2789_sign

private theorem derivativeNode47_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨321,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨161,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2790_eq derivativeCell2790_sign

private theorem derivativeNode47_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) ((⟨161,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode47_3_0 derivativeNode47_3_1

private theorem derivativeNode47_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨161,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨323,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2791_eq derivativeCell2791_sign

private theorem derivativeNode47_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨323,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨81,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2792_eq derivativeCell2792_sign

private theorem derivativeNode47_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨161,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨81,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode47_3_2 derivativeNode47_3_3

private theorem derivativeNode47_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) ((⟨81,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode47_2_0 derivativeNode47_2_1

private theorem derivativeNode47_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨81,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,64,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2793_eq derivativeCell2793_sign

private theorem derivativeNode47_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,64,by decide,by decide⟩ : ℚ):ℝ) ((⟨163,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2794_eq derivativeCell2794_sign

private theorem derivativeNode47_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨81,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨163,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode47_3_4 derivativeNode47_3_5

private theorem derivativeNode47_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨163,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨327,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2795_eq derivativeCell2795_sign

private theorem derivativeNode47_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨327,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2796_eq derivativeCell2796_sign

private theorem derivativeNode47_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨163,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode47_3_6 derivativeNode47_3_7

private theorem derivativeNode47_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨81,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode47_2_2 derivativeNode47_2_3

private theorem derivativeNode47_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode47_1_0 derivativeNode47_1_1

theorem derivativeRegion47 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,5,by decide,by decide⟩ : ℚ):ℝ) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode47_0_0

end Frankl.CertificateFeature
