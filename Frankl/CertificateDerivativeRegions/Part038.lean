import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part036
import Frankl.CertificateDerivativeCells.Part052
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode304_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨77,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3342_eq derivativeCell3342_sign

theorem derivativeRegion304 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨77,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨39,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode304_0_0

private theorem derivativeNode305_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨39,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3343_eq derivativeCell3343_sign

theorem derivativeRegion305 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨39,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨79,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode305_0_0

private theorem derivativeNode306_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨79,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨2,5,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3344_eq derivativeCell3344_sign

theorem derivativeRegion306 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨79,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨2,5,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode306_0_0

private theorem derivativeNode307_3_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1113,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3345_eq derivativeCell3345_sign

private theorem derivativeNode307_3_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1113,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨557,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3346_eq derivativeCell3346_sign

private theorem derivativeNode307_2_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨557,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode307_3_0 derivativeNode307_3_1

private theorem derivativeNode307_3_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨557,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨223,320,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3347_eq derivativeCell3347_sign

private theorem derivativeNode307_3_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨223,320,by decide,by decide⟩ : ℚ):ℝ) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3348_eq derivativeCell3348_sign

private theorem derivativeNode307_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨557,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode307_3_2 derivativeNode307_3_3

private theorem derivativeNode307_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode307_2_0 derivativeNode307_2_1

private theorem derivativeNode307_3_4 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨1117,1600,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3349_eq derivativeCell3349_sign

private theorem derivativeNode307_3_5 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨1117,1600,by decide,by decide⟩ : ℚ):ℝ) ((⟨559,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3350_eq derivativeCell3350_sign

private theorem derivativeNode307_2_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨559,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode307_3_4 derivativeNode307_3_5

private theorem derivativeNode307_2_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨559,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3351_eq derivativeCell3351_sign

private theorem derivativeNode307_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨279,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode307_2_2 derivativeNode307_2_3

private theorem derivativeNode307_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode307_1_0 derivativeNode307_1_1

theorem derivativeRegion307 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨139,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode307_0_0

private theorem derivativeNode308_2_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨561,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3352_eq derivativeCell3352_sign

private theorem derivativeNode308_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨561,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨281,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3353_eq derivativeCell3353_sign

private theorem derivativeNode308_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨281,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode308_2_0 derivativeNode308_2_1

private theorem derivativeNode308_2_2 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨281,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨563,800,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3354_eq derivativeCell3354_sign

private theorem derivativeNode308_2_3 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨563,800,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3355_eq derivativeCell3355_sign

private theorem derivativeNode308_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨281,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode308_2_2 derivativeNode308_2_3

private theorem derivativeNode308_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode308_1_0 derivativeNode308_1_1

theorem derivativeRegion308 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨7,10,by decide,by decide⟩ : ℚ):ℝ) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode308_0_0

private theorem derivativeNode309_2_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨113,160,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3356_eq derivativeCell3356_sign

private theorem derivativeNode309_2_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨113,160,by decide,by decide⟩ : ℚ):ℝ) ((⟨283,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3357_eq derivativeCell3357_sign

private theorem derivativeNode309_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨283,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode309_2_0 derivativeNode309_2_1

private theorem derivativeNode309_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨283,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3358_eq derivativeCell3358_sign

private theorem derivativeNode309_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode309_1_0 derivativeNode309_1_1

theorem derivativeRegion309 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨141,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode309_0_0

private theorem derivativeNode310_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨57,80,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3359_eq derivativeCell3359_sign

private theorem derivativeNode310_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨57,80,by decide,by decide⟩ : ℚ):ℝ) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3360_eq derivativeCell3360_sign

private theorem derivativeNode310_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode310_1_0 derivativeNode310_1_1

theorem derivativeRegion310 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨71,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode310_0_0

private theorem derivativeNode311_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨287,400,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3361_eq derivativeCell3361_sign

private theorem derivativeNode311_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨287,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3362_eq derivativeCell3362_sign

private theorem derivativeNode311_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  BoolMonotoneOn.join derivativeNode311_1_0 derivativeNode311_1_1

theorem derivativeRegion311 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨143,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨18,25,by decide,by decide⟩ : ℚ):ℝ) true :=
  derivativeNode311_0_0

end Frankl.CertificateFeature
