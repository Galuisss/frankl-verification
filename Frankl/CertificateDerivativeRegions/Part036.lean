import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part034
import Frankl.CertificateDerivativeCells.Part051
import Frankl.CertificateDerivativeCells.Part052
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode288_1_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨61,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨123,400,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3325_eq derivativeCell3325_sign

private theorem derivativeNode288_1_1 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨123,400,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3326_eq derivativeCell3326_sign

private theorem derivativeNode288_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨61,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  BoolMonotoneOn.join derivativeNode288_1_0 derivativeNode288_1_1

theorem derivativeRegion288 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨61,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨31,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode288_0_0

private theorem derivativeNode289_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨31,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨63,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3327_eq derivativeCell3327_sign

theorem derivativeRegion289 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨31,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨63,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode289_0_0

private theorem derivativeNode290_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨63,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨8,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3328_eq derivativeCell3328_sign

theorem derivativeRegion290 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨63,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨8,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode290_0_0

private theorem derivativeNode291_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨8,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3329_eq derivativeCell3329_sign

theorem derivativeRegion291 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨8,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode291_0_0

private theorem derivativeNode292_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨13,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3330_eq derivativeCell3330_sign

theorem derivativeRegion292 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨13,40,by decide,by decide⟩ : ℚ):ℝ) ((⟨33,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode292_0_0

private theorem derivativeNode293_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨33,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨67,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3331_eq derivativeCell3331_sign

theorem derivativeRegion293 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨33,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨67,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode293_0_0

private theorem derivativeNode294_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨67,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,50,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3332_eq derivativeCell3332_sign

theorem derivativeRegion294 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨67,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨17,50,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode294_0_0

private theorem derivativeNode295_0_0 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨17,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell3333_eq derivativeCell3333_sign

theorem derivativeRegion295 : BoolMonotoneOn (derivativeFunction ⟨1,by decide⟩) ((⟨17,50,by decide,by decide⟩ : ℚ):ℝ) ((⟨69,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode295_0_0

end Frankl.CertificateFeature
