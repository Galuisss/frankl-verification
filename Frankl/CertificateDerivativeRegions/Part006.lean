import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part004
import Frankl.CertificateDerivativeCells.Part043
import Frankl.CertificateDerivativeCells.Part044
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode48_3_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨329,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2797_eq derivativeCell2797_sign

private theorem derivativeNode48_3_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨329,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2798_eq derivativeCell2798_sign

private theorem derivativeNode48_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,160,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode48_3_0 derivativeNode48_3_1

private theorem derivativeNode48_3_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨331,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2799_eq derivativeCell2799_sign

private theorem derivativeNode48_3_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨331,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨83,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2800_eq derivativeCell2800_sign

private theorem derivativeNode48_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨33,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨83,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode48_3_2 derivativeNode48_3_3

private theorem derivativeNode48_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨83,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode48_2_0 derivativeNode48_2_1

private theorem derivativeNode48_3_4 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨83,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨333,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2801_eq derivativeCell2801_sign

private theorem derivativeNode48_3_5 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨333,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨167,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2802_eq derivativeCell2802_sign

private theorem derivativeNode48_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨83,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨167,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode48_3_4 derivativeNode48_3_5

private theorem derivativeNode48_3_6 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨167,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨67,320,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2803_eq derivativeCell2803_sign

private theorem derivativeNode48_3_7 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨67,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2804_eq derivativeCell2804_sign

private theorem derivativeNode48_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨167,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode48_3_6 derivativeNode48_3_7

private theorem derivativeNode48_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨83,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode48_2_2 derivativeNode48_2_3

private theorem derivativeNode48_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode48_1_0 derivativeNode48_1_1

theorem derivativeRegion48 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨41,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode48_0_0

private theorem derivativeNode49_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨169,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2805_eq derivativeCell2805_sign

private theorem derivativeNode49_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨169,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,80,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2806_eq derivativeCell2806_sign

private theorem derivativeNode49_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,80,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode49_2_0 derivativeNode49_2_1

private theorem derivativeNode49_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨171,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2807_eq derivativeCell2807_sign

private theorem derivativeNode49_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨171,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2808_eq derivativeCell2808_sign

private theorem derivativeNode49_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨17,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode49_2_2 derivativeNode49_2_3

private theorem derivativeNode49_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode49_1_0 derivativeNode49_1_1

theorem derivativeRegion49 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨21,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨43,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode49_0_0

private theorem derivativeNode50_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨173,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2809_eq derivativeCell2809_sign

private theorem derivativeNode50_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨173,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨87,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2810_eq derivativeCell2810_sign

private theorem derivativeNode50_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨87,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode50_2_0 derivativeNode50_2_1

private theorem derivativeNode50_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨87,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,32,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2811_eq derivativeCell2811_sign

private theorem derivativeNode50_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨7,32,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,50,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2812_eq derivativeCell2812_sign

private theorem derivativeNode50_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨87,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,50,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode50_2_2 derivativeNode50_2_3

private theorem derivativeNode50_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,50,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode50_1_0 derivativeNode50_1_1

theorem derivativeRegion50 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨43,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨11,50,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode50_0_0

private theorem derivativeNode51_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨177,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2813_eq derivativeCell2813_sign

private theorem derivativeNode51_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨177,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨89,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2814_eq derivativeCell2814_sign

private theorem derivativeNode51_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨89,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode51_2_0 derivativeNode51_2_1

private theorem derivativeNode51_2_2 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨89,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨179,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2815_eq derivativeCell2815_sign

private theorem derivativeNode51_2_3 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨179,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2816_eq derivativeCell2816_sign

private theorem derivativeNode51_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨89,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode51_2_2 derivativeNode51_2_3

private theorem derivativeNode51_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode51_1_0 derivativeNode51_1_1

theorem derivativeRegion51 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨11,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨9,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode51_0_0

private theorem derivativeNode52_2_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨181,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2817_eq derivativeCell2817_sign

private theorem derivativeNode52_2_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨181,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨91,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2818_eq derivativeCell2818_sign

private theorem derivativeNode52_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨91,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode52_2_0 derivativeNode52_2_1

private theorem derivativeNode52_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨91,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2819_eq derivativeCell2819_sign

private theorem derivativeNode52_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode52_1_0 derivativeNode52_1_1

theorem derivativeRegion52 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨9,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨23,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode52_0_0

private theorem derivativeNode53_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨93,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2820_eq derivativeCell2820_sign

private theorem derivativeNode53_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨93,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2821_eq derivativeCell2821_sign

private theorem derivativeNode53_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode53_1_0 derivativeNode53_1_1

theorem derivativeRegion53 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨23,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode53_0_0

private theorem derivativeNode54_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨19,80,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2822_eq derivativeCell2822_sign

private theorem derivativeNode54_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨19,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨6,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2823_eq derivativeCell2823_sign

private theorem derivativeNode54_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨6,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode54_1_0 derivativeNode54_1_1

theorem derivativeRegion54 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨47,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨6,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode54_0_0

private theorem derivativeNode55_1_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨97,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2824_eq derivativeCell2824_sign

private theorem derivativeNode55_1_1 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨97,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2825_eq derivativeCell2825_sign

private theorem derivativeNode55_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode55_1_0 derivativeNode55_1_1

theorem derivativeRegion55 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨6,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode55_0_0

end Frankl.CertificateFeature
