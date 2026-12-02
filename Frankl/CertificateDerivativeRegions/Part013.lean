import Frankl.CertificateDerivativeSound
import Frankl.CertificateDerivativeRegions.Part011
import Frankl.CertificateDerivativeCells.Part044
import Frankl.CertificateDerivativeCells.Part045
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics
private theorem derivativeNode104_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨97,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2877_eq derivativeCell2877_sign

theorem derivativeRegion104 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨97,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨49,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode104_0_0

private theorem derivativeNode105_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨99,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2878_eq derivativeCell2878_sign

theorem derivativeRegion105 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨49,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨99,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode105_0_0

private theorem derivativeNode106_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨99,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,2,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2879_eq derivativeCell2879_sign

theorem derivativeRegion106 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨99,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨1,2,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode106_0_0

private theorem derivativeNode107_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,2,by decide,by decide⟩ : ℚ):ℝ) ((⟨101,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2880_eq derivativeCell2880_sign

theorem derivativeRegion107 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨1,2,by decide,by decide⟩ : ℚ):ℝ) ((⟨101,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode107_0_0

private theorem derivativeNode108_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨101,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2881_eq derivativeCell2881_sign

theorem derivativeRegion108 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨101,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨51,100,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode108_0_0

private theorem derivativeNode109_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨103,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2882_eq derivativeCell2882_sign

theorem derivativeRegion109 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨51,100,by decide,by decide⟩ : ℚ):ℝ) ((⟨103,200,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode109_0_0

private theorem derivativeNode110_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨103,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2883_eq derivativeCell2883_sign

theorem derivativeRegion110 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨103,200,by decide,by decide⟩ : ℚ):ℝ) ((⟨13,25,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode110_0_0

private theorem derivativeNode111_0_0 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  checked_derivative_cell (by decide +kernel) (by decide +kernel) derivativeCell2884_eq derivativeCell2884_sign

theorem derivativeRegion111 : BoolMonotoneOn (derivativeFunction ⟨0,by decide⟩) ((⟨13,25,by decide,by decide⟩ : ℚ):ℝ) ((⟨21,40,by decide,by decide⟩ : ℚ):ℝ) false :=
  derivativeNode111_0_0

end Frankl.CertificateFeature
