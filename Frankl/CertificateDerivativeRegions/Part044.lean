import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part042
import Frankl.CertificateDerivativeCells.Part053
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode352_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨23,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3404_eq derivativeCell3404_sign

theorem derivativeRegion352 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨23,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨37,40,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode352_0_0

private theorem derivativeNode353_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨37,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨93,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3405_eq derivativeCell3405_sign

theorem derivativeRegion353 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨37,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨93,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode353_0_0

private theorem derivativeNode354_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨93,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨187,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3406_eq derivativeCell3406_sign

theorem derivativeRegion354 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨93,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨187,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode354_0_0

private theorem derivativeNode355_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨187,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨15,16,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3407_eq derivativeCell3407_sign

private theorem derivativeNode355_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨15,16,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3408_eq derivativeCell3408_sign

private theorem derivativeNode355_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨187,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode355_1_0 derivativeNode355_1_1

theorem derivativeRegion355 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨187,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode355_0_0

private theorem derivativeNode356_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨377,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3409_eq derivativeCell3409_sign

private theorem derivativeNode356_2_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨377,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨151,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3410_eq derivativeCell3410_sign

private theorem derivativeNode356_2_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨151,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3411_eq derivativeCell3411_sign

private theorem derivativeNode356_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨377,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode356_2_2 derivativeNode356_2_3

private theorem derivativeNode356_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode356_1_0 derivativeNode356_1_1

theorem derivativeRegion356 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨47,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode356_0_0

private theorem derivativeNode357_2_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨757,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3412_eq derivativeCell3412_sign

private theorem derivativeNode357_3_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨757,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨303,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3413_eq derivativeCell3413_sign

private theorem derivativeNode357_3_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨303,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨379,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3414_eq derivativeCell3414_sign

private theorem derivativeNode357_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨757,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨379,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode357_3_2 derivativeNode357_3_3

private theorem derivativeNode357_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨379,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode357_2_0 derivativeNode357_2_1

theorem derivativeRegion357 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨189,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨379,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode357_1_0

private theorem derivativeNode358_4_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨3041,3200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3415_eq derivativeCell3415_sign

private theorem derivativeNode358_4_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨3041,3200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1521,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3416_eq derivativeCell3416_sign

private theorem derivativeNode358_3_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨1521,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode358_4_0 derivativeNode358_4_1

private theorem derivativeNode358_3_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1521,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨761,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3417_eq derivativeCell3417_sign

private theorem derivativeNode358_2_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨761,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode358_3_0 derivativeNode358_3_1

private theorem derivativeNode358_3_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨761,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨1523,1600,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3418_eq derivativeCell3418_sign

private theorem derivativeNode358_3_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1523,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨381,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3419_eq derivativeCell3419_sign

private theorem derivativeNode358_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨761,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨381,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode358_3_2 derivativeNode358_3_3

private theorem derivativeNode358_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨381,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode358_2_0 derivativeNode358_2_1

private theorem derivativeNode358_2_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨381,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨763,800,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3420_eq derivativeCell3420_sign

private theorem derivativeNode358_2_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨763,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3421_eq derivativeCell3421_sign

private theorem derivativeNode358_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨381,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode358_2_2 derivativeNode358_2_3

private theorem derivativeNode358_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode358_1_0 derivativeNode358_1_1

theorem derivativeRegion358 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨19,20,by decide,by decide⟩ : ℚ):ℝ) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode358_0_0

private theorem derivativeNode359_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨383,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3422_eq derivativeCell3422_sign

private theorem derivativeNode359_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨383,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨24,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3423_eq derivativeCell3423_sign

private theorem derivativeNode359_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨24,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode359_1_0 derivativeNode359_1_1

theorem derivativeRegion359 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨191,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨24,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode359_0_0

end Frankl.CertificateFeature
