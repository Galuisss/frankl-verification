import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part407
import Frankl.CertificateFeatureReplay.Part405
import Frankl.CertificateActiveSets.Part041
import Frankl.CertificateActiveSets.Part042
import Frankl.CertificateActiveSets.Part043
import Frankl.CertificateActiveSets.Part044
import Frankl.CertificateActiveSets.Part045
import Frankl.CertificateActiveSets.Part046
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part022
import Frankl.CertificateDerivativeRegions.Part023
import Frankl.CertificateDerivativeRegions.Part024
import Frankl.CertificateDerivativeRegions.Part025
import Frankl.CertificateDerivativeRegions.Part041
import Frankl.CertificateDerivativeRegions.Part042
import Frankl.CertificateDerivativeRegions.Part043
import Frankl.CertificateDerivativeRegions.Part044
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n13024_0_0j0 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_0_0v (by simp) n13024_0_0t0
private theorem n13024_0_0j1 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_0_0v (by simp) n13024_0_0t1
private theorem n13024_0_0j2 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_0_0v (by simp) n13024_0_0t2
private theorem n13024_0_0j3 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_0_0v (by simp) n13024_0_0t3
private theorem n13024_0_0j6 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes164) n13024_0_0v (fun _ => activeSpan164) n13024_0_0t6
private theorem n13024_0_0j7 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_0_0v (by simp) n13024_0_0t7
private theorem n13024_0_0j8 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_0_0v (by simp) n13024_0_0t8
private theorem n13024_0_0j9 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_0_0v (by simp) n13024_0_0t9
private theorem n13024_2_0j5 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨5253,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_2_0v (by simp) n13024_2_0t5
private theorem n13024_2_1j5 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨5253,6400,by decide,by decide⟩ : ℚ) (⟨329,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_2_1v (by simp) n13024_2_1t5
private theorem n13024_1_0j5 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨329,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13024_2_0j5 n13024_2_1j5
private theorem n13024_1_1j5 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨329,400,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13024_1_1v (by simp) n13024_1_1t5
private theorem n13024_0_0j5 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13024_1_0j5 n13024_1_1j5
private theorem n13024_0_0j4 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion179.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13024_valid endpointValue13025_valid endpointPass13024_4
private theorem n13024_0_0j10 : SpanFeatureComponent (atomOwner ⟨13024,by decide⟩) 164 (⟨41,50,by decide,by decide⟩ : ℚ) (⟨33,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion332.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13024_valid endpointValue13025_valid endpointPass13024_10
theorem atomReplay13024 : Numerics.SpanFeatureBounds (atomOwner ⟨13024,by decide⟩) (atomSpan ⟨13024,by decide⟩) (atomLeft ⟨13024,by decide⟩) (atomRight ⟨13024,by decide⟩) := by
  have hs : atomSpan ⟨13024,by decide⟩ = 164 := by decide +kernel
  have hl : atomLeft ⟨13024,by decide⟩ = (⟨41,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13024,by decide⟩ = (⟨33,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13024_0_0j0
  · exact n13024_0_0j1
  · exact n13024_0_0j2
  · exact n13024_0_0j3
  · exact n13024_0_0j4
  · exact n13024_0_0j5
  · exact n13024_0_0j6
  · exact n13024_0_0j7
  · exact n13024_0_0j8
  · exact n13024_0_0j9
  · exact n13024_0_0j10
private theorem n13025_0_0j0 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13025_0_0v (by simp) n13025_0_0t0
private theorem n13025_0_0j1 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13025_0_0v (by simp) n13025_0_0t1
private theorem n13025_0_0j2 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13025_0_0v (by simp) n13025_0_0t2
private theorem n13025_0_0j3 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13025_0_0v (by simp) n13025_0_0t3
private theorem n13025_0_0j5 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13025_0_0v (by simp) n13025_0_0t5
private theorem n13025_0_0j6 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes165) n13025_0_0v (fun _ => activeSpan165) n13025_0_0t6
private theorem n13025_0_0j7 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13025_0_0v (by simp) n13025_0_0t7
private theorem n13025_0_0j8 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13025_0_0v (by simp) n13025_0_0t8
private theorem n13025_0_0j9 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13025_0_0v (by simp) n13025_0_0t9
private theorem n13025_0_0j4 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion180.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13025_valid endpointValue13026_valid endpointPass13025_4
private theorem n13025_0_0j10 : SpanFeatureComponent (atomOwner ⟨13025,by decide⟩) 165 (⟨33,40,by decide,by decide⟩ : ℚ) (⟨2231,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion333.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13025_valid endpointValue13026_valid endpointPass13025_10
theorem atomReplay13025 : Numerics.SpanFeatureBounds (atomOwner ⟨13025,by decide⟩) (atomSpan ⟨13025,by decide⟩) (atomLeft ⟨13025,by decide⟩) (atomRight ⟨13025,by decide⟩) := by
  have hs : atomSpan ⟨13025,by decide⟩ = 165 := by decide +kernel
  have hl : atomLeft ⟨13025,by decide⟩ = (⟨33,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13025,by decide⟩ = (⟨2231,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13025_0_0j0
  · exact n13025_0_0j1
  · exact n13025_0_0j2
  · exact n13025_0_0j3
  · exact n13025_0_0j4
  · exact n13025_0_0j5
  · exact n13025_0_0j6
  · exact n13025_0_0j7
  · exact n13025_0_0j8
  · exact n13025_0_0j9
  · exact n13025_0_0j10
private theorem n13026_0_0j0 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_0_0v (by simp) n13026_0_0t0
private theorem n13026_0_0j1 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_0_0v (by simp) n13026_0_0t1
private theorem n13026_0_0j2 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_0_0v (by simp) n13026_0_0t2
private theorem n13026_0_0j3 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_0_0v (by simp) n13026_0_0t3
private theorem n13026_0_0j6 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes165) n13026_0_0v (fun _ => activeSpan165) n13026_0_0t6
private theorem n13026_0_0j7 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_0_0v (by simp) n13026_0_0t7
private theorem n13026_0_0j8 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_0_0v (by simp) n13026_0_0t8
private theorem n13026_0_0j9 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_0_0v (by simp) n13026_0_0t9
private theorem n13026_2_0j5 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨331,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_2_0v (by simp) n13026_2_0t5
private theorem n13026_2_1j5 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨331,400,by decide,by decide⟩ : ℚ) (⟨179,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_2_1v (by simp) n13026_2_1t5
private theorem n13026_1_0j5 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨179,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13026_2_0j5 n13026_2_1j5
private theorem n13026_1_1j5 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨179,216,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13026_1_1v (by simp) n13026_1_1t5
private theorem n13026_0_0j5 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13026_1_0j5 n13026_1_1j5
private theorem n13026_0_0j4 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion180.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13026_valid endpointValue13027_valid endpointPass13026_4
private theorem n13026_0_0j10 : SpanFeatureComponent (atomOwner ⟨13026,by decide⟩) 165 (⟨2231,2700,by decide,by decide⟩ : ℚ) (⟨83,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion333.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13026_valid endpointValue13027_valid endpointPass13026_10
theorem atomReplay13026 : Numerics.SpanFeatureBounds (atomOwner ⟨13026,by decide⟩) (atomSpan ⟨13026,by decide⟩) (atomLeft ⟨13026,by decide⟩) (atomRight ⟨13026,by decide⟩) := by
  have hs : atomSpan ⟨13026,by decide⟩ = 165 := by decide +kernel
  have hl : atomLeft ⟨13026,by decide⟩ = (⟨2231,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13026,by decide⟩ = (⟨83,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13026_0_0j0
  · exact n13026_0_0j1
  · exact n13026_0_0j2
  · exact n13026_0_0j3
  · exact n13026_0_0j4
  · exact n13026_0_0j5
  · exact n13026_0_0j6
  · exact n13026_0_0j7
  · exact n13026_0_0j8
  · exact n13026_0_0j9
  · exact n13026_0_0j10
private theorem n13027_0_0j0 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13027_0_0v (by simp) n13027_0_0t0
private theorem n13027_0_0j1 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13027_0_0v (by simp) n13027_0_0t1
private theorem n13027_0_0j2 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13027_0_0v (by simp) n13027_0_0t2
private theorem n13027_0_0j3 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13027_0_0v (by simp) n13027_0_0t3
private theorem n13027_0_0j6 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes166) n13027_0_0v (fun _ => activeSpan166) n13027_0_0t6
private theorem n13027_0_0j7 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13027_0_0v (by simp) n13027_0_0t7
private theorem n13027_0_0j8 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13027_0_0v (by simp) n13027_0_0t8
private theorem n13027_0_0j9 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13027_0_0v (by simp) n13027_0_0t9
private theorem n13027_1_0j5 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨4489,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13027_1_0v (by simp) n13027_1_0t5
private theorem n13027_1_1j5 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨4489,5400,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13027_1_1v (by simp) n13027_1_1t5
private theorem n13027_0_0j5 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13027_1_0j5 n13027_1_1j5
private theorem n13027_0_0j4 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion181.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13027_valid endpointValue13028_valid endpointPass13027_4
private theorem n13027_0_0j10 : SpanFeatureComponent (atomOwner ⟨13027,by decide⟩) 166 (⟨83,100,by decide,by decide⟩ : ℚ) (⟨2251,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion334.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13027_valid endpointValue13028_valid endpointPass13027_10
theorem atomReplay13027 : Numerics.SpanFeatureBounds (atomOwner ⟨13027,by decide⟩) (atomSpan ⟨13027,by decide⟩) (atomLeft ⟨13027,by decide⟩) (atomRight ⟨13027,by decide⟩) := by
  have hs : atomSpan ⟨13027,by decide⟩ = 166 := by decide +kernel
  have hl : atomLeft ⟨13027,by decide⟩ = (⟨83,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13027,by decide⟩ = (⟨2251,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13027_0_0j0
  · exact n13027_0_0j1
  · exact n13027_0_0j2
  · exact n13027_0_0j3
  · exact n13027_0_0j4
  · exact n13027_0_0j5
  · exact n13027_0_0j6
  · exact n13027_0_0j7
  · exact n13027_0_0j8
  · exact n13027_0_0j9
  · exact n13027_0_0j10
private theorem n13028_0_0j0 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13028_0_0v (by simp) n13028_0_0t0
private theorem n13028_0_0j1 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13028_0_0v (by simp) n13028_0_0t1
private theorem n13028_0_0j2 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13028_0_0v (by simp) n13028_0_0t2
private theorem n13028_0_0j3 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13028_0_0v (by simp) n13028_0_0t3
private theorem n13028_0_0j5 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13028_0_0v (by simp) n13028_0_0t5
private theorem n13028_0_0j6 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes166) n13028_0_0v (fun _ => activeSpan166) n13028_0_0t6
private theorem n13028_0_0j7 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13028_0_0v (by simp) n13028_0_0t7
private theorem n13028_0_0j8 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13028_0_0v (by simp) n13028_0_0t8
private theorem n13028_0_0j9 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13028_0_0v (by simp) n13028_0_0t9
private theorem n13028_0_0j4 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion181.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13028_valid endpointValue13029_valid endpointPass13028_4
private theorem n13028_0_0j10 : SpanFeatureComponent (atomOwner ⟨13028,by decide⟩) 166 (⟨2251,2700,by decide,by decide⟩ : ℚ) (⟨167,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion334.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13028_valid endpointValue13029_valid endpointPass13028_10
theorem atomReplay13028 : Numerics.SpanFeatureBounds (atomOwner ⟨13028,by decide⟩) (atomSpan ⟨13028,by decide⟩) (atomLeft ⟨13028,by decide⟩) (atomRight ⟨13028,by decide⟩) := by
  have hs : atomSpan ⟨13028,by decide⟩ = 166 := by decide +kernel
  have hl : atomLeft ⟨13028,by decide⟩ = (⟨2251,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13028,by decide⟩ = (⟨167,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13028_0_0j0
  · exact n13028_0_0j1
  · exact n13028_0_0j2
  · exact n13028_0_0j3
  · exact n13028_0_0j4
  · exact n13028_0_0j5
  · exact n13028_0_0j6
  · exact n13028_0_0j7
  · exact n13028_0_0j8
  · exact n13028_0_0j9
  · exact n13028_0_0j10
private theorem n13029_0_0j0 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13029_0_0v (by simp) n13029_0_0t0
private theorem n13029_0_0j1 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13029_0_0v (by simp) n13029_0_0t1
private theorem n13029_0_0j2 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13029_0_0v (by simp) n13029_0_0t2
private theorem n13029_0_0j3 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13029_0_0v (by simp) n13029_0_0t3
private theorem n13029_0_0j5 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13029_0_0v (by simp) n13029_0_0t5
private theorem n13029_0_0j6 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes167) n13029_0_0v (fun _ => activeSpan167) n13029_0_0t6
private theorem n13029_0_0j7 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13029_0_0v (by simp) n13029_0_0t7
private theorem n13029_0_0j8 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13029_0_0v (by simp) n13029_0_0t8
private theorem n13029_0_0j9 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13029_0_0v (by simp) n13029_0_0t9
private theorem n13029_0_0j4 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion182.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13029_valid endpointValue13030_valid endpointPass13029_4
private theorem n13029_0_0j10 : SpanFeatureComponent (atomOwner ⟨13029,by decide⟩) 167 (⟨167,200,by decide,by decide⟩ : ℚ) (⟨21,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion335.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13029_valid endpointValue13030_valid endpointPass13029_10
theorem atomReplay13029 : Numerics.SpanFeatureBounds (atomOwner ⟨13029,by decide⟩) (atomSpan ⟨13029,by decide⟩) (atomLeft ⟨13029,by decide⟩) (atomRight ⟨13029,by decide⟩) := by
  have hs : atomSpan ⟨13029,by decide⟩ = 167 := by decide +kernel
  have hl : atomLeft ⟨13029,by decide⟩ = (⟨167,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13029,by decide⟩ = (⟨21,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13029_0_0j0
  · exact n13029_0_0j1
  · exact n13029_0_0j2
  · exact n13029_0_0j3
  · exact n13029_0_0j4
  · exact n13029_0_0j5
  · exact n13029_0_0j6
  · exact n13029_0_0j7
  · exact n13029_0_0j8
  · exact n13029_0_0j9
  · exact n13029_0_0j10
private theorem n13030_0_0j0 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_0_0v (by simp) n13030_0_0t0
private theorem n13030_0_0j1 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_0_0v (by simp) n13030_0_0t1
private theorem n13030_0_0j2 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_0_0v (by simp) n13030_0_0t2
private theorem n13030_0_0j3 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_0_0v (by simp) n13030_0_0t3
private theorem n13030_0_0j6 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes168) n13030_0_0v (fun _ => activeSpan168) n13030_0_0t6
private theorem n13030_0_0j7 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_0_0v (by simp) n13030_0_0t7
private theorem n13030_0_0j8 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_0_0v (by simp) n13030_0_0t8
private theorem n13030_0_0j9 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_0_0v (by simp) n13030_0_0t9
private theorem n13030_2_0j5 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨5381,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_2_0v (by simp) n13030_2_0t5
private theorem n13030_2_1j5 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨5381,6400,by decide,by decide⟩ : ℚ) (⟨337,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_2_1v (by simp) n13030_2_1t5
private theorem n13030_1_0j5 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨337,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13030_2_0j5 n13030_2_1j5
private theorem n13030_1_1j5 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨337,400,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13030_1_1v (by simp) n13030_1_1t5
private theorem n13030_0_0j5 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13030_1_0j5 n13030_1_1j5
private theorem n13030_0_0j4 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion183.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13030_valid endpointValue13031_valid endpointPass13030_4
private theorem n13030_0_0j10 : SpanFeatureComponent (atomOwner ⟨13030,by decide⟩) 168 (⟨21,25,by decide,by decide⟩ : ℚ) (⟨169,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion336.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13030_valid endpointValue13031_valid endpointPass13030_10
theorem atomReplay13030 : Numerics.SpanFeatureBounds (atomOwner ⟨13030,by decide⟩) (atomSpan ⟨13030,by decide⟩) (atomLeft ⟨13030,by decide⟩) (atomRight ⟨13030,by decide⟩) := by
  have hs : atomSpan ⟨13030,by decide⟩ = 168 := by decide +kernel
  have hl : atomLeft ⟨13030,by decide⟩ = (⟨21,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13030,by decide⟩ = (⟨169,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13030_0_0j0
  · exact n13030_0_0j1
  · exact n13030_0_0j2
  · exact n13030_0_0j3
  · exact n13030_0_0j4
  · exact n13030_0_0j5
  · exact n13030_0_0j6
  · exact n13030_0_0j7
  · exact n13030_0_0j8
  · exact n13030_0_0j9
  · exact n13030_0_0j10
private theorem n13031_0_0j0 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13031_0_0v (by simp) n13031_0_0t0
private theorem n13031_0_0j1 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13031_0_0v (by simp) n13031_0_0t1
private theorem n13031_0_0j2 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13031_0_0v (by simp) n13031_0_0t2
private theorem n13031_0_0j3 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13031_0_0v (by simp) n13031_0_0t3
private theorem n13031_0_0j5 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13031_0_0v (by simp) n13031_0_0t5
private theorem n13031_0_0j6 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes169) n13031_0_0v (fun _ => activeSpan169) n13031_0_0t6
private theorem n13031_0_0j7 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13031_0_0v (by simp) n13031_0_0t7
private theorem n13031_0_0j8 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13031_0_0v (by simp) n13031_0_0t8
private theorem n13031_0_0j9 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13031_0_0v (by simp) n13031_0_0t9
private theorem n13031_0_0j4 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion184.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13031_valid endpointValue13032_valid endpointPass13031_4
private theorem n13031_0_0j10 : SpanFeatureComponent (atomOwner ⟨13031,by decide⟩) 169 (⟨169,200,by decide,by decide⟩ : ℚ) (⟨457,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion337.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13031_valid endpointValue13032_valid endpointPass13031_10
theorem atomReplay13031 : Numerics.SpanFeatureBounds (atomOwner ⟨13031,by decide⟩) (atomSpan ⟨13031,by decide⟩) (atomLeft ⟨13031,by decide⟩) (atomRight ⟨13031,by decide⟩) := by
  have hs : atomSpan ⟨13031,by decide⟩ = 169 := by decide +kernel
  have hl : atomLeft ⟨13031,by decide⟩ = (⟨169,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13031,by decide⟩ = (⟨457,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13031_0_0j0
  · exact n13031_0_0j1
  · exact n13031_0_0j2
  · exact n13031_0_0j3
  · exact n13031_0_0j4
  · exact n13031_0_0j5
  · exact n13031_0_0j6
  · exact n13031_0_0j7
  · exact n13031_0_0j8
  · exact n13031_0_0j9
  · exact n13031_0_0j10
private theorem n13032_0_0j0 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_0_0v (by simp) n13032_0_0t0
private theorem n13032_0_0j1 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_0_0v (by simp) n13032_0_0t1
private theorem n13032_0_0j2 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_0_0v (by simp) n13032_0_0t2
private theorem n13032_0_0j3 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_0_0v (by simp) n13032_0_0t3
private theorem n13032_0_0j6 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes169) n13032_0_0v (fun _ => activeSpan169) n13032_0_0t6
private theorem n13032_0_0j7 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_0_0v (by simp) n13032_0_0t7
private theorem n13032_0_0j8 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_0_0v (by simp) n13032_0_0t8
private theorem n13032_0_0j9 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_0_0v (by simp) n13032_0_0t9
private theorem n13032_3_0j5 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨146341,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_3_0v (by simp) n13032_3_0t5
private theorem n13032_3_1j5 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨146341,172800,by decide,by decide⟩ : ℚ) (⟨339,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_3_1v (by simp) n13032_3_1t5
private theorem n13032_2_0j5 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨339,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13032_3_0j5 n13032_3_1j5
private theorem n13032_2_1j5 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨339,400,by decide,by decide⟩ : ℚ) (⟨4583,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_2_1v (by simp) n13032_2_1t5
private theorem n13032_1_0j5 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨4583,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13032_2_0j5 n13032_2_1j5
private theorem n13032_1_1j5 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨4583,5400,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13032_1_1v (by simp) n13032_1_1t5
private theorem n13032_0_0j5 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13032_1_0j5 n13032_1_1j5
private theorem n13032_0_0j4 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion184.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13032_valid endpointValue13033_valid endpointPass13032_4
private theorem n13032_0_0j10 : SpanFeatureComponent (atomOwner ⟨13032,by decide⟩) 169 (⟨457,540,by decide,by decide⟩ : ℚ) (⟨17,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion337.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13032_valid endpointValue13033_valid endpointPass13032_10
theorem atomReplay13032 : Numerics.SpanFeatureBounds (atomOwner ⟨13032,by decide⟩) (atomSpan ⟨13032,by decide⟩) (atomLeft ⟨13032,by decide⟩) (atomRight ⟨13032,by decide⟩) := by
  have hs : atomSpan ⟨13032,by decide⟩ = 169 := by decide +kernel
  have hl : atomLeft ⟨13032,by decide⟩ = (⟨457,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13032,by decide⟩ = (⟨17,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13032_0_0j0
  · exact n13032_0_0j1
  · exact n13032_0_0j2
  · exact n13032_0_0j3
  · exact n13032_0_0j4
  · exact n13032_0_0j5
  · exact n13032_0_0j6
  · exact n13032_0_0j7
  · exact n13032_0_0j8
  · exact n13032_0_0j9
  · exact n13032_0_0j10
private theorem n13033_0_0j0 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_0_0v (by simp) n13033_0_0t0
private theorem n13033_0_0j1 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_0_0v (by simp) n13033_0_0t1
private theorem n13033_0_0j2 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_0_0v (by simp) n13033_0_0t2
private theorem n13033_0_0j3 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_0_0v (by simp) n13033_0_0t3
private theorem n13033_0_0j6 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes170) n13033_0_0v (fun _ => activeSpan170) n13033_0_0t6
private theorem n13033_0_0j7 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_0_0v (by simp) n13033_0_0t7
private theorem n13033_0_0j8 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_0_0v (by simp) n13033_0_0t8
private theorem n13033_0_0j9 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_0_0v (by simp) n13033_0_0t9
private theorem n13033_2_0j5 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨574,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_2_0v (by simp) n13033_2_0t5
private theorem n13033_2_1j5 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨574,675,by decide,by decide⟩ : ℚ) (⟨4597,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_2_1v (by simp) n13033_2_1t5
private theorem n13033_1_0j5 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨4597,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13033_2_0j5 n13033_2_1j5
private theorem n13033_1_1j5 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨4597,5400,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13033_1_1v (by simp) n13033_1_1t5
private theorem n13033_0_0j5 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13033_1_0j5 n13033_1_1j5
private theorem n13033_0_0j4 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion185.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13033_valid endpointValue13034_valid endpointPass13033_4
private theorem n13033_0_0j10 : SpanFeatureComponent (atomOwner ⟨13033,by decide⟩) 170 (⟨17,20,by decide,by decide⟩ : ℚ) (⟨461,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion338.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13033_valid endpointValue13034_valid endpointPass13033_10
theorem atomReplay13033 : Numerics.SpanFeatureBounds (atomOwner ⟨13033,by decide⟩) (atomSpan ⟨13033,by decide⟩) (atomLeft ⟨13033,by decide⟩) (atomRight ⟨13033,by decide⟩) := by
  have hs : atomSpan ⟨13033,by decide⟩ = 170 := by decide +kernel
  have hl : atomLeft ⟨13033,by decide⟩ = (⟨17,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13033,by decide⟩ = (⟨461,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13033_0_0j0
  · exact n13033_0_0j1
  · exact n13033_0_0j2
  · exact n13033_0_0j3
  · exact n13033_0_0j4
  · exact n13033_0_0j5
  · exact n13033_0_0j6
  · exact n13033_0_0j7
  · exact n13033_0_0j8
  · exact n13033_0_0j9
  · exact n13033_0_0j10
private theorem n13034_0_0j0 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13034_0_0v (by simp) n13034_0_0t0
private theorem n13034_0_0j1 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13034_0_0v (by simp) n13034_0_0t1
private theorem n13034_0_0j2 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13034_0_0v (by simp) n13034_0_0t2
private theorem n13034_0_0j3 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13034_0_0v (by simp) n13034_0_0t3
private theorem n13034_0_0j6 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes170) n13034_0_0v (fun _ => activeSpan170) n13034_0_0t6
private theorem n13034_0_0j7 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13034_0_0v (by simp) n13034_0_0t7
private theorem n13034_0_0j8 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13034_0_0v (by simp) n13034_0_0t8
private theorem n13034_0_0j9 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13034_0_0v (by simp) n13034_0_0t9
private theorem n13034_1_0j5 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨923,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13034_1_0v (by simp) n13034_1_0t5
private theorem n13034_1_1j5 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨923,1080,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13034_1_1v (by simp) n13034_1_1t5
private theorem n13034_0_0j5 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13034_1_0j5 n13034_1_1j5
private theorem n13034_0_0j4 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion185.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13034_valid endpointValue13035_valid endpointPass13034_4
private theorem n13034_0_0j10 : SpanFeatureComponent (atomOwner ⟨13034,by decide⟩) 170 (⟨461,540,by decide,by decide⟩ : ℚ) (⟨171,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion338.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13034_valid endpointValue13035_valid endpointPass13034_10
theorem atomReplay13034 : Numerics.SpanFeatureBounds (atomOwner ⟨13034,by decide⟩) (atomSpan ⟨13034,by decide⟩) (atomLeft ⟨13034,by decide⟩) (atomRight ⟨13034,by decide⟩) := by
  have hs : atomSpan ⟨13034,by decide⟩ = 170 := by decide +kernel
  have hl : atomLeft ⟨13034,by decide⟩ = (⟨461,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13034,by decide⟩ = (⟨171,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13034_0_0j0
  · exact n13034_0_0j1
  · exact n13034_0_0j2
  · exact n13034_0_0j3
  · exact n13034_0_0j4
  · exact n13034_0_0j5
  · exact n13034_0_0j6
  · exact n13034_0_0j7
  · exact n13034_0_0j8
  · exact n13034_0_0j9
  · exact n13034_0_0j10
private theorem n13035_0_0j0 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13035_0_0v (by simp) n13035_0_0t0
private theorem n13035_0_0j1 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13035_0_0v (by simp) n13035_0_0t1
private theorem n13035_0_0j2 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13035_0_0v (by simp) n13035_0_0t2
private theorem n13035_0_0j3 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13035_0_0v (by simp) n13035_0_0t3
private theorem n13035_0_0j5 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13035_0_0v (by simp) n13035_0_0t5
private theorem n13035_0_0j6 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes171) n13035_0_0v (fun _ => activeSpan171) n13035_0_0t6
private theorem n13035_0_0j7 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13035_0_0v (by simp) n13035_0_0t7
private theorem n13035_0_0j8 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13035_0_0v (by simp) n13035_0_0t8
private theorem n13035_0_0j9 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13035_0_0v (by simp) n13035_0_0t9
private theorem n13035_0_0j4 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion186.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13035_valid endpointValue13036_valid endpointPass13035_4
private theorem n13035_0_0j10 : SpanFeatureComponent (atomOwner ⟨13035,by decide⟩) 171 (⟨171,200,by decide,by decide⟩ : ℚ) (⟨43,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion339.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13035_valid endpointValue13036_valid endpointPass13035_10
theorem atomReplay13035 : Numerics.SpanFeatureBounds (atomOwner ⟨13035,by decide⟩) (atomSpan ⟨13035,by decide⟩) (atomLeft ⟨13035,by decide⟩) (atomRight ⟨13035,by decide⟩) := by
  have hs : atomSpan ⟨13035,by decide⟩ = 171 := by decide +kernel
  have hl : atomLeft ⟨13035,by decide⟩ = (⟨171,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13035,by decide⟩ = (⟨43,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13035_0_0j0
  · exact n13035_0_0j1
  · exact n13035_0_0j2
  · exact n13035_0_0j3
  · exact n13035_0_0j4
  · exact n13035_0_0j5
  · exact n13035_0_0j6
  · exact n13035_0_0j7
  · exact n13035_0_0j8
  · exact n13035_0_0j9
  · exact n13035_0_0j10
private theorem n13036_0_0j0 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_0_0v (by simp) n13036_0_0t0
private theorem n13036_0_0j1 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_0_0v (by simp) n13036_0_0t1
private theorem n13036_0_0j2 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_0_0v (by simp) n13036_0_0t2
private theorem n13036_0_0j3 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_0_0v (by simp) n13036_0_0t3
private theorem n13036_0_0j6 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes172) n13036_0_0v (fun _ => activeSpan172) n13036_0_0t6
private theorem n13036_0_0j7 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_0_0v (by simp) n13036_0_0t7
private theorem n13036_0_0j8 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_0_0v (by simp) n13036_0_0t8
private theorem n13036_0_0j9 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_0_0v (by simp) n13036_0_0t9
private theorem n13036_3_0j5 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨44043,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_3_0v (by simp) n13036_3_0t5
private theorem n13036_3_1j5 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨44043,51200,by decide,by decide⟩ : ℚ) (⟨5509,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_3_1v (by simp) n13036_3_1t5
private theorem n13036_2_0j5 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨5509,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13036_3_0j5 n13036_3_1j5
private theorem n13036_2_1j5 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨5509,6400,by decide,by decide⟩ : ℚ) (⟨69,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_2_1v (by simp) n13036_2_1t5
private theorem n13036_1_0j5 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨69,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13036_2_0j5 n13036_2_1j5
private theorem n13036_1_1j5 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨69,80,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13036_1_1v (by simp) n13036_1_1t5
private theorem n13036_0_0j5 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13036_1_0j5 n13036_1_1j5
private theorem n13036_0_0j4 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion187.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13036_valid endpointValue13037_valid endpointPass13036_4
private theorem n13036_0_0j10 : SpanFeatureComponent (atomOwner ⟨13036,by decide⟩) 172 (⟨43,50,by decide,by decide⟩ : ℚ) (⟨173,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion340.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13036_valid endpointValue13037_valid endpointPass13036_10
theorem atomReplay13036 : Numerics.SpanFeatureBounds (atomOwner ⟨13036,by decide⟩) (atomSpan ⟨13036,by decide⟩) (atomLeft ⟨13036,by decide⟩) (atomRight ⟨13036,by decide⟩) := by
  have hs : atomSpan ⟨13036,by decide⟩ = 172 := by decide +kernel
  have hl : atomLeft ⟨13036,by decide⟩ = (⟨43,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13036,by decide⟩ = (⟨173,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13036_0_0j0
  · exact n13036_0_0j1
  · exact n13036_0_0j2
  · exact n13036_0_0j3
  · exact n13036_0_0j4
  · exact n13036_0_0j5
  · exact n13036_0_0j6
  · exact n13036_0_0j7
  · exact n13036_0_0j8
  · exact n13036_0_0j9
  · exact n13036_0_0j10
private theorem n13037_0_0j0 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13037_0_0v (by simp) n13037_0_0t0
private theorem n13037_0_0j1 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13037_0_0v (by simp) n13037_0_0t1
private theorem n13037_0_0j2 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13037_0_0v (by simp) n13037_0_0t2
private theorem n13037_0_0j3 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13037_0_0v (by simp) n13037_0_0t3
private theorem n13037_0_0j5 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13037_0_0v (by simp) n13037_0_0t5
private theorem n13037_0_0j6 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes173) n13037_0_0v (fun _ => activeSpan173) n13037_0_0t6
private theorem n13037_0_0j7 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13037_0_0v (by simp) n13037_0_0t7
private theorem n13037_0_0j8 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13037_0_0v (by simp) n13037_0_0t8
private theorem n13037_0_0j9 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13037_0_0v (by simp) n13037_0_0t9
private theorem n13037_0_0j4 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion188.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13037_valid endpointValue13038_valid endpointPass13037_4
private theorem n13037_0_0j10 : SpanFeatureComponent (atomOwner ⟨13037,by decide⟩) 173 (⟨173,200,by decide,by decide⟩ : ℚ) (⟨2339,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion341.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13037_valid endpointValue13038_valid endpointPass13037_10
theorem atomReplay13037 : Numerics.SpanFeatureBounds (atomOwner ⟨13037,by decide⟩) (atomSpan ⟨13037,by decide⟩) (atomLeft ⟨13037,by decide⟩) (atomRight ⟨13037,by decide⟩) := by
  have hs : atomSpan ⟨13037,by decide⟩ = 173 := by decide +kernel
  have hl : atomLeft ⟨13037,by decide⟩ = (⟨173,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13037,by decide⟩ = (⟨2339,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13037_0_0j0
  · exact n13037_0_0j1
  · exact n13037_0_0j2
  · exact n13037_0_0j3
  · exact n13037_0_0j4
  · exact n13037_0_0j5
  · exact n13037_0_0j6
  · exact n13037_0_0j7
  · exact n13037_0_0j8
  · exact n13037_0_0j9
  · exact n13037_0_0j10
private theorem n13038_0_0j0 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_0_0v (by simp) n13038_0_0t0
private theorem n13038_0_0j1 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_0_0v (by simp) n13038_0_0t1
private theorem n13038_0_0j2 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_0_0v (by simp) n13038_0_0t2
private theorem n13038_0_0j3 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_0_0v (by simp) n13038_0_0t3
private theorem n13038_0_0j6 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes173) n13038_0_0v (fun _ => activeSpan173) n13038_0_0t6
private theorem n13038_0_0j7 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_0_0v (by simp) n13038_0_0t7
private theorem n13038_0_0j8 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_0_0v (by simp) n13038_0_0t8
private theorem n13038_0_0j9 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_0_0v (by simp) n13038_0_0t9
private theorem n13038_3_0j5 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨149797,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_3_0v (by simp) n13038_3_0t5
private theorem n13038_3_1j5 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨149797,172800,by decide,by decide⟩ : ℚ) (⟨347,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_3_1v (by simp) n13038_3_1t5
private theorem n13038_2_0j5 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨347,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13038_3_0j5 n13038_3_1j5
private theorem n13038_2_1j5 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨347,400,by decide,by decide⟩ : ℚ) (⟨4691,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_2_1v (by simp) n13038_2_1t5
private theorem n13038_1_0j5 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨4691,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13038_2_0j5 n13038_2_1j5
private theorem n13038_1_1j5 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨4691,5400,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13038_1_1v (by simp) n13038_1_1t5
private theorem n13038_0_0j5 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13038_1_0j5 n13038_1_1j5
private theorem n13038_0_0j4 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion188.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13038_valid endpointValue13039_valid endpointPass13038_4
private theorem n13038_0_0j10 : SpanFeatureComponent (atomOwner ⟨13038,by decide⟩) 173 (⟨2339,2700,by decide,by decide⟩ : ℚ) (⟨87,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion341.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13038_valid endpointValue13039_valid endpointPass13038_10
theorem atomReplay13038 : Numerics.SpanFeatureBounds (atomOwner ⟨13038,by decide⟩) (atomSpan ⟨13038,by decide⟩) (atomLeft ⟨13038,by decide⟩) (atomRight ⟨13038,by decide⟩) := by
  have hs : atomSpan ⟨13038,by decide⟩ = 173 := by decide +kernel
  have hl : atomLeft ⟨13038,by decide⟩ = (⟨2339,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13038,by decide⟩ = (⟨87,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13038_0_0j0
  · exact n13038_0_0j1
  · exact n13038_0_0j2
  · exact n13038_0_0j3
  · exact n13038_0_0j4
  · exact n13038_0_0j5
  · exact n13038_0_0j6
  · exact n13038_0_0j7
  · exact n13038_0_0j8
  · exact n13038_0_0j9
  · exact n13038_0_0j10
private theorem n13039_0_0j0 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13039_0_0v (by simp) n13039_0_0t0
private theorem n13039_0_0j1 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13039_0_0v (by simp) n13039_0_0t1
private theorem n13039_0_0j2 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13039_0_0v (by simp) n13039_0_0t2
private theorem n13039_0_0j3 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13039_0_0v (by simp) n13039_0_0t3
private theorem n13039_0_0j5 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13039_0_0v (by simp) n13039_0_0t5
private theorem n13039_0_0j6 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes174) n13039_0_0v (fun _ => activeSpan174) n13039_0_0t6
private theorem n13039_0_0j7 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13039_0_0v (by simp) n13039_0_0t7
private theorem n13039_0_0j8 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13039_0_0v (by simp) n13039_0_0t8
private theorem n13039_0_0j9 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13039_0_0v (by simp) n13039_0_0t9
private theorem n13039_0_0j4 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion189.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13039_valid endpointValue13040_valid endpointPass13039_4
private theorem n13039_0_0j10 : SpanFeatureComponent (atomOwner ⟨13039,by decide⟩) 174 (⟨87,100,by decide,by decide⟩ : ℚ) (⟨2359,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion342.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13039_valid endpointValue13040_valid endpointPass13039_10
theorem atomReplay13039 : Numerics.SpanFeatureBounds (atomOwner ⟨13039,by decide⟩) (atomSpan ⟨13039,by decide⟩) (atomLeft ⟨13039,by decide⟩) (atomRight ⟨13039,by decide⟩) := by
  have hs : atomSpan ⟨13039,by decide⟩ = 174 := by decide +kernel
  have hl : atomLeft ⟨13039,by decide⟩ = (⟨87,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13039,by decide⟩ = (⟨2359,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13039_0_0j0
  · exact n13039_0_0j1
  · exact n13039_0_0j2
  · exact n13039_0_0j3
  · exact n13039_0_0j4
  · exact n13039_0_0j5
  · exact n13039_0_0j6
  · exact n13039_0_0j7
  · exact n13039_0_0j8
  · exact n13039_0_0j9
  · exact n13039_0_0j10
private theorem n13040_0_0j0 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_0_0v (by simp) n13040_0_0t0
private theorem n13040_0_0j1 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_0_0v (by simp) n13040_0_0t1
private theorem n13040_0_0j2 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_0_0v (by simp) n13040_0_0t2
private theorem n13040_0_0j3 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_0_0v (by simp) n13040_0_0t3
private theorem n13040_0_0j6 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes174) n13040_0_0v (fun _ => activeSpan174) n13040_0_0t6
private theorem n13040_0_0j7 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_0_0v (by simp) n13040_0_0t7
private theorem n13040_0_0j8 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_0_0v (by simp) n13040_0_0t8
private theorem n13040_0_0j9 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_0_0v (by simp) n13040_0_0t9
private theorem n13040_2_0j5 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨1119,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_2_0v (by simp) n13040_2_0t5
private theorem n13040_2_1j5 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨1119,1280,by decide,by decide⟩ : ℚ) (⟨4723,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_2_1v (by simp) n13040_2_1t5
private theorem n13040_1_0j5 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨4723,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13040_2_0j5 n13040_2_1j5
private theorem n13040_1_1j5 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨4723,5400,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13040_1_1v (by simp) n13040_1_1t5
private theorem n13040_0_0j5 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13040_1_0j5 n13040_1_1j5
private theorem n13040_0_0j4 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion189.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13040_valid endpointValue13041_valid endpointPass13040_4
private theorem n13040_0_0j10 : SpanFeatureComponent (atomOwner ⟨13040,by decide⟩) 174 (⟨2359,2700,by decide,by decide⟩ : ℚ) (⟨7,8,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion342.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13040_valid endpointValue13041_valid endpointPass13040_10
theorem atomReplay13040 : Numerics.SpanFeatureBounds (atomOwner ⟨13040,by decide⟩) (atomSpan ⟨13040,by decide⟩) (atomLeft ⟨13040,by decide⟩) (atomRight ⟨13040,by decide⟩) := by
  have hs : atomSpan ⟨13040,by decide⟩ = 174 := by decide +kernel
  have hl : atomLeft ⟨13040,by decide⟩ = (⟨2359,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13040,by decide⟩ = (⟨7,8,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13040_0_0j0
  · exact n13040_0_0j1
  · exact n13040_0_0j2
  · exact n13040_0_0j3
  · exact n13040_0_0j4
  · exact n13040_0_0j5
  · exact n13040_0_0j6
  · exact n13040_0_0j7
  · exact n13040_0_0j8
  · exact n13040_0_0j9
  · exact n13040_0_0j10
private theorem n13041_0_0j0 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13041_0_0v (by simp) n13041_0_0t0
private theorem n13041_0_0j1 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13041_0_0v (by simp) n13041_0_0t1
private theorem n13041_0_0j2 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13041_0_0v (by simp) n13041_0_0t2
private theorem n13041_0_0j3 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13041_0_0v (by simp) n13041_0_0t3
private theorem n13041_0_0j5 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13041_0_0v (by simp) n13041_0_0t5
private theorem n13041_0_0j6 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes175) n13041_0_0v (fun _ => activeSpan175) n13041_0_0t6
private theorem n13041_0_0j7 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13041_0_0v (by simp) n13041_0_0t7
private theorem n13041_0_0j8 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13041_0_0v (by simp) n13041_0_0t8
private theorem n13041_0_0j9 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13041_0_0v (by simp) n13041_0_0t9
private theorem n13041_0_0j4 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion190.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13041_valid endpointValue13042_valid endpointPass13041_4
private theorem n13041_0_0j10 : SpanFeatureComponent (atomOwner ⟨13041,by decide⟩) 175 (⟨7,8,by decide,by decide⟩ : ℚ) (⟨22,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion343.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13041_valid endpointValue13042_valid endpointPass13041_10
theorem atomReplay13041 : Numerics.SpanFeatureBounds (atomOwner ⟨13041,by decide⟩) (atomSpan ⟨13041,by decide⟩) (atomLeft ⟨13041,by decide⟩) (atomRight ⟨13041,by decide⟩) := by
  have hs : atomSpan ⟨13041,by decide⟩ = 175 := by decide +kernel
  have hl : atomLeft ⟨13041,by decide⟩ = (⟨7,8,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13041,by decide⟩ = (⟨22,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13041_0_0j0
  · exact n13041_0_0j1
  · exact n13041_0_0j2
  · exact n13041_0_0j3
  · exact n13041_0_0j4
  · exact n13041_0_0j5
  · exact n13041_0_0j6
  · exact n13041_0_0j7
  · exact n13041_0_0j8
  · exact n13041_0_0j9
  · exact n13041_0_0j10
private theorem n13042_0_0j0 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_0_0v (by simp) n13042_0_0t0
private theorem n13042_0_0j1 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_0_0v (by simp) n13042_0_0t1
private theorem n13042_0_0j2 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_0_0v (by simp) n13042_0_0t2
private theorem n13042_0_0j3 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_0_0v (by simp) n13042_0_0t3
private theorem n13042_0_0j6 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes176) n13042_0_0v (fun _ => activeSpan176) n13042_0_0t6
private theorem n13042_0_0j7 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_0_0v (by simp) n13042_0_0t7
private theorem n13042_0_0j8 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_0_0v (by simp) n13042_0_0t8
private theorem n13042_0_0j9 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_0_0v (by simp) n13042_0_0t9
private theorem n13042_3_0j5 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨45067,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_3_0v (by simp) n13042_3_0t5
private theorem n13042_3_1j5 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨45067,51200,by decide,by decide⟩ : ℚ) (⟨5637,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_3_1v (by simp) n13042_3_1t5
private theorem n13042_2_0j5 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨5637,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13042_3_0j5 n13042_3_1j5
private theorem n13042_2_1j5 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨5637,6400,by decide,by decide⟩ : ℚ) (⟨353,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_2_1v (by simp) n13042_2_1t5
private theorem n13042_1_0j5 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨353,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13042_2_0j5 n13042_2_1j5
private theorem n13042_1_1j5 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨353,400,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13042_1_1v (by simp) n13042_1_1t5
private theorem n13042_0_0j5 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13042_1_0j5 n13042_1_1j5
private theorem n13042_0_0j4 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion191.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13042_valid endpointValue13043_valid endpointPass13042_4
private theorem n13042_0_0j10 : SpanFeatureComponent (atomOwner ⟨13042,by decide⟩) 176 (⟨22,25,by decide,by decide⟩ : ℚ) (⟨177,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion344.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13042_valid endpointValue13043_valid endpointPass13042_10
theorem atomReplay13042 : Numerics.SpanFeatureBounds (atomOwner ⟨13042,by decide⟩) (atomSpan ⟨13042,by decide⟩) (atomLeft ⟨13042,by decide⟩) (atomRight ⟨13042,by decide⟩) := by
  have hs : atomSpan ⟨13042,by decide⟩ = 176 := by decide +kernel
  have hl : atomLeft ⟨13042,by decide⟩ = (⟨22,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13042,by decide⟩ = (⟨177,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13042_0_0j0
  · exact n13042_0_0j1
  · exact n13042_0_0j2
  · exact n13042_0_0j3
  · exact n13042_0_0j4
  · exact n13042_0_0j5
  · exact n13042_0_0j6
  · exact n13042_0_0j7
  · exact n13042_0_0j8
  · exact n13042_0_0j9
  · exact n13042_0_0j10
private theorem n13043_0_0j0 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13043_0_0v (by simp) n13043_0_0t0
private theorem n13043_0_0j1 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13043_0_0v (by simp) n13043_0_0t1
private theorem n13043_0_0j2 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13043_0_0v (by simp) n13043_0_0t2
private theorem n13043_0_0j3 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13043_0_0v (by simp) n13043_0_0t3
private theorem n13043_0_0j5 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13043_0_0v (by simp) n13043_0_0t5
private theorem n13043_0_0j6 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes177) n13043_0_0v (fun _ => activeSpan177) n13043_0_0t6
private theorem n13043_0_0j7 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13043_0_0v (by simp) n13043_0_0t7
private theorem n13043_0_0j8 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13043_0_0v (by simp) n13043_0_0t8
private theorem n13043_0_0j9 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13043_0_0v (by simp) n13043_0_0t9
private theorem n13043_0_0j4 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion192.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13043_valid endpointValue13044_valid endpointPass13043_4
private theorem n13043_0_0j10 : SpanFeatureComponent (atomOwner ⟨13043,by decide⟩) 177 (⟨177,200,by decide,by decide⟩ : ℚ) (⟨2393,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion345.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13043_valid endpointValue13044_valid endpointPass13043_10
theorem atomReplay13043 : Numerics.SpanFeatureBounds (atomOwner ⟨13043,by decide⟩) (atomSpan ⟨13043,by decide⟩) (atomLeft ⟨13043,by decide⟩) (atomRight ⟨13043,by decide⟩) := by
  have hs : atomSpan ⟨13043,by decide⟩ = 177 := by decide +kernel
  have hl : atomLeft ⟨13043,by decide⟩ = (⟨177,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13043,by decide⟩ = (⟨2393,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13043_0_0j0
  · exact n13043_0_0j1
  · exact n13043_0_0j2
  · exact n13043_0_0j3
  · exact n13043_0_0j4
  · exact n13043_0_0j5
  · exact n13043_0_0j6
  · exact n13043_0_0j7
  · exact n13043_0_0j8
  · exact n13043_0_0j9
  · exact n13043_0_0j10
private theorem n13044_0_0j0 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_0_0v (by simp) n13044_0_0t0
private theorem n13044_0_0j1 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_0_0v (by simp) n13044_0_0t1
private theorem n13044_0_0j2 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_0_0v (by simp) n13044_0_0t2
private theorem n13044_0_0j3 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_0_0v (by simp) n13044_0_0t3
private theorem n13044_0_0j6 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes177) n13044_0_0v (fun _ => activeSpan177) n13044_0_0t6
private theorem n13044_0_0j7 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_0_0v (by simp) n13044_0_0t7
private theorem n13044_0_0j8 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_0_0v (by simp) n13044_0_0t8
private theorem n13044_0_0j9 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_0_0v (by simp) n13044_0_0t9
private theorem n13044_3_0j5 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨153253,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_3_0v (by simp) n13044_3_0t5
private theorem n13044_3_1j5 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨153253,172800,by decide,by decide⟩ : ℚ) (⟨71,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_3_1v (by simp) n13044_3_1t5
private theorem n13044_2_0j5 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨71,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13044_3_0j5 n13044_3_1j5
private theorem n13044_2_1j5 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨71,80,by decide,by decide⟩ : ℚ) (⟨4799,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_2_1v (by simp) n13044_2_1t5
private theorem n13044_1_0j5 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨4799,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13044_2_0j5 n13044_2_1j5
private theorem n13044_1_1j5 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨4799,5400,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13044_1_1v (by simp) n13044_1_1t5
private theorem n13044_0_0j5 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13044_1_0j5 n13044_1_1j5
private theorem n13044_0_0j4 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion192.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13044_valid endpointValue13045_valid endpointPass13044_4
private theorem n13044_0_0j10 : SpanFeatureComponent (atomOwner ⟨13044,by decide⟩) 177 (⟨2393,2700,by decide,by decide⟩ : ℚ) (⟨89,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion345.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13044_valid endpointValue13045_valid endpointPass13044_10
theorem atomReplay13044 : Numerics.SpanFeatureBounds (atomOwner ⟨13044,by decide⟩) (atomSpan ⟨13044,by decide⟩) (atomLeft ⟨13044,by decide⟩) (atomRight ⟨13044,by decide⟩) := by
  have hs : atomSpan ⟨13044,by decide⟩ = 177 := by decide +kernel
  have hl : atomLeft ⟨13044,by decide⟩ = (⟨2393,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13044,by decide⟩ = (⟨89,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13044_0_0j0
  · exact n13044_0_0j1
  · exact n13044_0_0j2
  · exact n13044_0_0j3
  · exact n13044_0_0j4
  · exact n13044_0_0j5
  · exact n13044_0_0j6
  · exact n13044_0_0j7
  · exact n13044_0_0j8
  · exact n13044_0_0j9
  · exact n13044_0_0j10
private theorem n13045_0_0j0 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13045_0_0v (by simp) n13045_0_0t0
private theorem n13045_0_0j1 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13045_0_0v (by simp) n13045_0_0t1
private theorem n13045_0_0j2 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13045_0_0v (by simp) n13045_0_0t2
private theorem n13045_0_0j3 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13045_0_0v (by simp) n13045_0_0t3
private theorem n13045_0_0j5 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13045_0_0v (by simp) n13045_0_0t5
private theorem n13045_0_0j6 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes178) n13045_0_0v (fun _ => activeSpan178) n13045_0_0t6
private theorem n13045_0_0j7 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13045_0_0v (by simp) n13045_0_0t7
private theorem n13045_0_0j8 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13045_0_0v (by simp) n13045_0_0t8
private theorem n13045_0_0j9 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13045_0_0v (by simp) n13045_0_0t9
private theorem n13045_0_0j4 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion193.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13045_valid endpointValue13046_valid endpointPass13045_4
private theorem n13045_0_0j10 : SpanFeatureComponent (atomOwner ⟨13045,by decide⟩) 178 (⟨89,100,by decide,by decide⟩ : ℚ) (⟨2413,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion346.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13045_valid endpointValue13046_valid endpointPass13045_10
theorem atomReplay13045 : Numerics.SpanFeatureBounds (atomOwner ⟨13045,by decide⟩) (atomSpan ⟨13045,by decide⟩) (atomLeft ⟨13045,by decide⟩) (atomRight ⟨13045,by decide⟩) := by
  have hs : atomSpan ⟨13045,by decide⟩ = 178 := by decide +kernel
  have hl : atomLeft ⟨13045,by decide⟩ = (⟨89,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13045,by decide⟩ = (⟨2413,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13045_0_0j0
  · exact n13045_0_0j1
  · exact n13045_0_0j2
  · exact n13045_0_0j3
  · exact n13045_0_0j4
  · exact n13045_0_0j5
  · exact n13045_0_0j6
  · exact n13045_0_0j7
  · exact n13045_0_0j8
  · exact n13045_0_0j9
  · exact n13045_0_0j10
private theorem n13046_0_0j0 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_0_0v (by simp) n13046_0_0t0
private theorem n13046_0_0j1 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_0_0v (by simp) n13046_0_0t1
private theorem n13046_0_0j2 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_0_0v (by simp) n13046_0_0t2
private theorem n13046_0_0j3 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_0_0v (by simp) n13046_0_0t3
private theorem n13046_0_0j6 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes178) n13046_0_0v (fun _ => activeSpan178) n13046_0_0t6
private theorem n13046_0_0j7 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_0_0v (by simp) n13046_0_0t7
private theorem n13046_0_0j8 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_0_0v (by simp) n13046_0_0t8
private theorem n13046_0_0j9 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_0_0v (by simp) n13046_0_0t9
private theorem n13046_2_0j5 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨5723,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_2_0v (by simp) n13046_2_0t5
private theorem n13046_2_1j5 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨5723,6400,by decide,by decide⟩ : ℚ) (⟨4831,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_2_1v (by simp) n13046_2_1t5
private theorem n13046_1_0j5 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨4831,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13046_2_0j5 n13046_2_1j5
private theorem n13046_1_1j5 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨4831,5400,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13046_1_1v (by simp) n13046_1_1t5
private theorem n13046_0_0j5 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13046_1_0j5 n13046_1_1j5
private theorem n13046_0_0j4 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion193.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13046_valid endpointValue13047_valid endpointPass13046_4
private theorem n13046_0_0j10 : SpanFeatureComponent (atomOwner ⟨13046,by decide⟩) 178 (⟨2413,2700,by decide,by decide⟩ : ℚ) (⟨179,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion346.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13046_valid endpointValue13047_valid endpointPass13046_10
theorem atomReplay13046 : Numerics.SpanFeatureBounds (atomOwner ⟨13046,by decide⟩) (atomSpan ⟨13046,by decide⟩) (atomLeft ⟨13046,by decide⟩) (atomRight ⟨13046,by decide⟩) := by
  have hs : atomSpan ⟨13046,by decide⟩ = 178 := by decide +kernel
  have hl : atomLeft ⟨13046,by decide⟩ = (⟨2413,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13046,by decide⟩ = (⟨179,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13046_0_0j0
  · exact n13046_0_0j1
  · exact n13046_0_0j2
  · exact n13046_0_0j3
  · exact n13046_0_0j4
  · exact n13046_0_0j5
  · exact n13046_0_0j6
  · exact n13046_0_0j7
  · exact n13046_0_0j8
  · exact n13046_0_0j9
  · exact n13046_0_0j10
private theorem n13047_0_0j0 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13047_0_0v (by simp) n13047_0_0t0
private theorem n13047_0_0j1 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13047_0_0v (by simp) n13047_0_0t1
private theorem n13047_0_0j2 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13047_0_0v (by simp) n13047_0_0t2
private theorem n13047_0_0j3 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13047_0_0v (by simp) n13047_0_0t3
private theorem n13047_0_0j5 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13047_0_0v (by simp) n13047_0_0t5
private theorem n13047_0_0j6 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes179) n13047_0_0v (fun _ => activeSpan179) n13047_0_0t6
private theorem n13047_0_0j7 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13047_0_0v (by simp) n13047_0_0t7
private theorem n13047_0_0j8 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13047_0_0v (by simp) n13047_0_0t8
private theorem n13047_0_0j9 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13047_0_0v (by simp) n13047_0_0t9
private theorem n13047_0_0j4 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion194.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13047_valid endpointValue13048_valid endpointPass13047_4
private theorem n13047_0_0j10 : SpanFeatureComponent (atomOwner ⟨13047,by decide⟩) 179 (⟨179,200,by decide,by decide⟩ : ℚ) (⟨9,10,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion347.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13047_valid endpointValue13048_valid endpointPass13047_10
theorem atomReplay13047 : Numerics.SpanFeatureBounds (atomOwner ⟨13047,by decide⟩) (atomSpan ⟨13047,by decide⟩) (atomLeft ⟨13047,by decide⟩) (atomRight ⟨13047,by decide⟩) := by
  have hs : atomSpan ⟨13047,by decide⟩ = 179 := by decide +kernel
  have hl : atomLeft ⟨13047,by decide⟩ = (⟨179,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13047,by decide⟩ = (⟨9,10,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13047_0_0j0
  · exact n13047_0_0j1
  · exact n13047_0_0j2
  · exact n13047_0_0j3
  · exact n13047_0_0j4
  · exact n13047_0_0j5
  · exact n13047_0_0j6
  · exact n13047_0_0j7
  · exact n13047_0_0j8
  · exact n13047_0_0j9
  · exact n13047_0_0j10
private theorem n13048_0_0j0 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_0_0v (by simp) n13048_0_0t0
private theorem n13048_0_0j1 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_0_0v (by simp) n13048_0_0t1
private theorem n13048_0_0j2 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_0_0v (by simp) n13048_0_0t2
private theorem n13048_0_0j3 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_0_0v (by simp) n13048_0_0t3
private theorem n13048_0_0j6 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes180) n13048_0_0v (fun _ => activeSpan180) n13048_0_0t6
private theorem n13048_0_0j7 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_0_0v (by simp) n13048_0_0t7
private theorem n13048_0_0j8 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_0_0v (by simp) n13048_0_0t8
private theorem n13048_0_0j9 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_0_0v (by simp) n13048_0_0t9
private theorem n13048_3_0j5 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨46091,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_3_0v (by simp) n13048_3_0t5
private theorem n13048_3_1j5 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨46091,51200,by decide,by decide⟩ : ℚ) (⟨1153,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_3_1v (by simp) n13048_3_1t5
private theorem n13048_2_0j5 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨1153,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13048_3_0j5 n13048_3_1j5
private theorem n13048_2_1j5 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨1153,1280,by decide,by decide⟩ : ℚ) (⟨361,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_2_1v (by simp) n13048_2_1t5
private theorem n13048_1_0j5 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨361,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13048_2_0j5 n13048_2_1j5
private theorem n13048_1_1j5 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨361,400,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13048_1_1v (by simp) n13048_1_1t5
private theorem n13048_0_0j5 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13048_1_0j5 n13048_1_1j5
private theorem n13048_0_0j4 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion195.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13048_valid endpointValue13049_valid endpointPass13048_4
private theorem n13048_0_0j10 : SpanFeatureComponent (atomOwner ⟨13048,by decide⟩) 180 (⟨9,10,by decide,by decide⟩ : ℚ) (⟨181,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion348.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13048_valid endpointValue13049_valid endpointPass13048_10
theorem atomReplay13048 : Numerics.SpanFeatureBounds (atomOwner ⟨13048,by decide⟩) (atomSpan ⟨13048,by decide⟩) (atomLeft ⟨13048,by decide⟩) (atomRight ⟨13048,by decide⟩) := by
  have hs : atomSpan ⟨13048,by decide⟩ = 180 := by decide +kernel
  have hl : atomLeft ⟨13048,by decide⟩ = (⟨9,10,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13048,by decide⟩ = (⟨181,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13048_0_0j0
  · exact n13048_0_0j1
  · exact n13048_0_0j2
  · exact n13048_0_0j3
  · exact n13048_0_0j4
  · exact n13048_0_0j5
  · exact n13048_0_0j6
  · exact n13048_0_0j7
  · exact n13048_0_0j8
  · exact n13048_0_0j9
  · exact n13048_0_0j10
private theorem n13049_0_0j0 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13049_0_0v (by simp) n13049_0_0t0
private theorem n13049_0_0j1 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13049_0_0v (by simp) n13049_0_0t1
private theorem n13049_0_0j2 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13049_0_0v (by simp) n13049_0_0t2
private theorem n13049_0_0j3 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13049_0_0v (by simp) n13049_0_0t3
private theorem n13049_0_0j5 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13049_0_0v (by simp) n13049_0_0t5
private theorem n13049_0_0j6 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes181) n13049_0_0v (fun _ => activeSpan181) n13049_0_0t6
private theorem n13049_0_0j7 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13049_0_0v (by simp) n13049_0_0t7
private theorem n13049_0_0j8 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13049_0_0v (by simp) n13049_0_0t8
private theorem n13049_0_0j9 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13049_0_0v (by simp) n13049_0_0t9
private theorem n13049_0_0j4 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion196.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13049_valid endpointValue13050_valid endpointPass13049_4
private theorem n13049_0_0j10 : SpanFeatureComponent (atomOwner ⟨13049,by decide⟩) 181 (⟨181,200,by decide,by decide⟩ : ℚ) (⟨2447,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion349.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13049_valid endpointValue13050_valid endpointPass13049_10
theorem atomReplay13049 : Numerics.SpanFeatureBounds (atomOwner ⟨13049,by decide⟩) (atomSpan ⟨13049,by decide⟩) (atomLeft ⟨13049,by decide⟩) (atomRight ⟨13049,by decide⟩) := by
  have hs : atomSpan ⟨13049,by decide⟩ = 181 := by decide +kernel
  have hl : atomLeft ⟨13049,by decide⟩ = (⟨181,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13049,by decide⟩ = (⟨2447,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13049_0_0j0
  · exact n13049_0_0j1
  · exact n13049_0_0j2
  · exact n13049_0_0j3
  · exact n13049_0_0j4
  · exact n13049_0_0j5
  · exact n13049_0_0j6
  · exact n13049_0_0j7
  · exact n13049_0_0j8
  · exact n13049_0_0j9
  · exact n13049_0_0j10
private theorem n13050_0_0j0 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_0_0v (by simp) n13050_0_0t0
private theorem n13050_0_0j1 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_0_0v (by simp) n13050_0_0t1
private theorem n13050_0_0j2 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_0_0v (by simp) n13050_0_0t2
private theorem n13050_0_0j3 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_0_0v (by simp) n13050_0_0t3
private theorem n13050_0_0j6 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes181) n13050_0_0v (fun _ => activeSpan181) n13050_0_0t6
private theorem n13050_0_0j7 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_0_0v (by simp) n13050_0_0t7
private theorem n13050_0_0j8 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_0_0v (by simp) n13050_0_0t8
private theorem n13050_0_0j9 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_0_0v (by simp) n13050_0_0t9
private theorem n13050_3_0j5 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨156709,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_3_0v (by simp) n13050_3_0t5
private theorem n13050_3_1j5 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨156709,172800,by decide,by decide⟩ : ℚ) (⟨363,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_3_1v (by simp) n13050_3_1t5
private theorem n13050_2_0j5 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨363,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13050_3_0j5 n13050_3_1j5
private theorem n13050_2_1j5 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨363,400,by decide,by decide⟩ : ℚ) (⟨4907,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_2_1v (by simp) n13050_2_1t5
private theorem n13050_1_0j5 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨4907,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13050_2_0j5 n13050_2_1j5
private theorem n13050_1_1j5 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨4907,5400,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13050_1_1v (by simp) n13050_1_1t5
private theorem n13050_0_0j5 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13050_1_0j5 n13050_1_1j5
private theorem n13050_0_0j4 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion196.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13050_valid endpointValue13051_valid endpointPass13050_4
private theorem n13050_0_0j10 : SpanFeatureComponent (atomOwner ⟨13050,by decide⟩) 181 (⟨2447,2700,by decide,by decide⟩ : ℚ) (⟨91,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion349.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13050_valid endpointValue13051_valid endpointPass13050_10
theorem atomReplay13050 : Numerics.SpanFeatureBounds (atomOwner ⟨13050,by decide⟩) (atomSpan ⟨13050,by decide⟩) (atomLeft ⟨13050,by decide⟩) (atomRight ⟨13050,by decide⟩) := by
  have hs : atomSpan ⟨13050,by decide⟩ = 181 := by decide +kernel
  have hl : atomLeft ⟨13050,by decide⟩ = (⟨2447,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13050,by decide⟩ = (⟨91,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13050_0_0j0
  · exact n13050_0_0j1
  · exact n13050_0_0j2
  · exact n13050_0_0j3
  · exact n13050_0_0j4
  · exact n13050_0_0j5
  · exact n13050_0_0j6
  · exact n13050_0_0j7
  · exact n13050_0_0j8
  · exact n13050_0_0j9
  · exact n13050_0_0j10
private theorem n13051_0_0j0 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13051_0_0v (by simp) n13051_0_0t0
private theorem n13051_0_0j1 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13051_0_0v (by simp) n13051_0_0t1
private theorem n13051_0_0j2 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13051_0_0v (by simp) n13051_0_0t2
private theorem n13051_0_0j3 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13051_0_0v (by simp) n13051_0_0t3
private theorem n13051_0_0j5 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13051_0_0v (by simp) n13051_0_0t5
private theorem n13051_0_0j6 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes182) n13051_0_0v (fun _ => activeSpan182) n13051_0_0t6
private theorem n13051_0_0j7 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13051_0_0v (by simp) n13051_0_0t7
private theorem n13051_0_0j8 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13051_0_0v (by simp) n13051_0_0t8
private theorem n13051_0_0j9 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13051_0_0v (by simp) n13051_0_0t9
private theorem n13051_0_0j4 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion197.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13051_valid endpointValue13052_valid endpointPass13051_4
private theorem n13051_0_0j10 : SpanFeatureComponent (atomOwner ⟨13051,by decide⟩) 182 (⟨91,100,by decide,by decide⟩ : ℚ) (⟨2467,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion350.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13051_valid endpointValue13052_valid endpointPass13051_10
theorem atomReplay13051 : Numerics.SpanFeatureBounds (atomOwner ⟨13051,by decide⟩) (atomSpan ⟨13051,by decide⟩) (atomLeft ⟨13051,by decide⟩) (atomRight ⟨13051,by decide⟩) := by
  have hs : atomSpan ⟨13051,by decide⟩ = 182 := by decide +kernel
  have hl : atomLeft ⟨13051,by decide⟩ = (⟨91,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13051,by decide⟩ = (⟨2467,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13051_0_0j0
  · exact n13051_0_0j1
  · exact n13051_0_0j2
  · exact n13051_0_0j3
  · exact n13051_0_0j4
  · exact n13051_0_0j5
  · exact n13051_0_0j6
  · exact n13051_0_0j7
  · exact n13051_0_0j8
  · exact n13051_0_0j9
  · exact n13051_0_0j10
private theorem n13052_0_0j0 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_0_0v (by simp) n13052_0_0t0
private theorem n13052_0_0j1 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_0_0v (by simp) n13052_0_0t1
private theorem n13052_0_0j2 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_0_0v (by simp) n13052_0_0t2
private theorem n13052_0_0j3 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_0_0v (by simp) n13052_0_0t3
private theorem n13052_0_0j6 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes182) n13052_0_0v (fun _ => activeSpan182) n13052_0_0t6
private theorem n13052_0_0j7 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_0_0v (by simp) n13052_0_0t7
private theorem n13052_0_0j8 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_0_0v (by simp) n13052_0_0t8
private theorem n13052_0_0j9 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_0_0v (by simp) n13052_0_0t9
private theorem n13052_2_0j5 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨5851,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_2_0v (by simp) n13052_2_0t5
private theorem n13052_2_1j5 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨5851,6400,by decide,by decide⟩ : ℚ) (⟨4939,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_2_1v (by simp) n13052_2_1t5
private theorem n13052_1_0j5 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨4939,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13052_2_0j5 n13052_2_1j5
private theorem n13052_1_1j5 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨4939,5400,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13052_1_1v (by simp) n13052_1_1t5
private theorem n13052_0_0j5 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13052_1_0j5 n13052_1_1j5
private theorem n13052_0_0j4 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion197.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13052_valid endpointValue13053_valid endpointPass13052_4
private theorem n13052_0_0j10 : SpanFeatureComponent (atomOwner ⟨13052,by decide⟩) 182 (⟨2467,2700,by decide,by decide⟩ : ℚ) (⟨183,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion350.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13052_valid endpointValue13053_valid endpointPass13052_10
theorem atomReplay13052 : Numerics.SpanFeatureBounds (atomOwner ⟨13052,by decide⟩) (atomSpan ⟨13052,by decide⟩) (atomLeft ⟨13052,by decide⟩) (atomRight ⟨13052,by decide⟩) := by
  have hs : atomSpan ⟨13052,by decide⟩ = 182 := by decide +kernel
  have hl : atomLeft ⟨13052,by decide⟩ = (⟨2467,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13052,by decide⟩ = (⟨183,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13052_0_0j0
  · exact n13052_0_0j1
  · exact n13052_0_0j2
  · exact n13052_0_0j3
  · exact n13052_0_0j4
  · exact n13052_0_0j5
  · exact n13052_0_0j6
  · exact n13052_0_0j7
  · exact n13052_0_0j8
  · exact n13052_0_0j9
  · exact n13052_0_0j10
private theorem n13053_0_0j0 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13053_0_0v (by simp) n13053_0_0t0
private theorem n13053_0_0j1 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13053_0_0v (by simp) n13053_0_0t1
private theorem n13053_0_0j2 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13053_0_0v (by simp) n13053_0_0t2
private theorem n13053_0_0j3 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13053_0_0v (by simp) n13053_0_0t3
private theorem n13053_0_0j5 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13053_0_0v (by simp) n13053_0_0t5
private theorem n13053_0_0j6 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes183) n13053_0_0v (fun _ => activeSpan183) n13053_0_0t6
private theorem n13053_0_0j7 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13053_0_0v (by simp) n13053_0_0t7
private theorem n13053_0_0j8 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13053_0_0v (by simp) n13053_0_0t8
private theorem n13053_0_0j9 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13053_0_0v (by simp) n13053_0_0t9
private theorem n13053_0_0j4 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion198.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13053_valid endpointValue13054_valid endpointPass13053_4
private theorem n13053_0_0j10 : SpanFeatureComponent (atomOwner ⟨13053,by decide⟩) 183 (⟨183,200,by decide,by decide⟩ : ℚ) (⟨23,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion351.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13053_valid endpointValue13054_valid endpointPass13053_10
theorem atomReplay13053 : Numerics.SpanFeatureBounds (atomOwner ⟨13053,by decide⟩) (atomSpan ⟨13053,by decide⟩) (atomLeft ⟨13053,by decide⟩) (atomRight ⟨13053,by decide⟩) := by
  have hs : atomSpan ⟨13053,by decide⟩ = 183 := by decide +kernel
  have hl : atomLeft ⟨13053,by decide⟩ = (⟨183,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13053,by decide⟩ = (⟨23,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13053_0_0j0
  · exact n13053_0_0j1
  · exact n13053_0_0j2
  · exact n13053_0_0j3
  · exact n13053_0_0j4
  · exact n13053_0_0j5
  · exact n13053_0_0j6
  · exact n13053_0_0j7
  · exact n13053_0_0j8
  · exact n13053_0_0j9
  · exact n13053_0_0j10
private theorem n13054_0_0j0 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_0_0v (by simp) n13054_0_0t0
private theorem n13054_0_0j1 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_0_0v (by simp) n13054_0_0t1
private theorem n13054_0_0j2 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_0_0v (by simp) n13054_0_0t2
private theorem n13054_0_0j3 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_0_0v (by simp) n13054_0_0t3
private theorem n13054_0_0j6 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes184) n13054_0_0v (fun _ => activeSpan184) n13054_0_0t6
private theorem n13054_0_0j7 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_0_0v (by simp) n13054_0_0t7
private theorem n13054_0_0j8 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_0_0v (by simp) n13054_0_0t8
private theorem n13054_0_0j9 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_0_0v (by simp) n13054_0_0t9
private theorem n13054_3_0j5 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨9423,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_3_0v (by simp) n13054_3_0t5
private theorem n13054_3_1j5 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨9423,10240,by decide,by decide⟩ : ℚ) (⟨5893,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_3_1v (by simp) n13054_3_1t5
private theorem n13054_2_0j5 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨5893,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13054_3_0j5 n13054_3_1j5
private theorem n13054_2_1j5 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨5893,6400,by decide,by decide⟩ : ℚ) (⟨369,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_2_1v (by simp) n13054_2_1t5
private theorem n13054_1_0j5 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨369,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13054_2_0j5 n13054_2_1j5
private theorem n13054_1_1j5 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨369,400,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13054_1_1v (by simp) n13054_1_1t5
private theorem n13054_0_0j5 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n13054_1_0j5 n13054_1_1j5
private theorem n13054_0_0j4 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion199.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13054_valid endpointValue13055_valid endpointPass13054_4
private theorem n13054_0_0j10 : SpanFeatureComponent (atomOwner ⟨13054,by decide⟩) 184 (⟨23,25,by decide,by decide⟩ : ℚ) (⟨37,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion352.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13054_valid endpointValue13055_valid endpointPass13054_10
theorem atomReplay13054 : Numerics.SpanFeatureBounds (atomOwner ⟨13054,by decide⟩) (atomSpan ⟨13054,by decide⟩) (atomLeft ⟨13054,by decide⟩) (atomRight ⟨13054,by decide⟩) := by
  have hs : atomSpan ⟨13054,by decide⟩ = 184 := by decide +kernel
  have hl : atomLeft ⟨13054,by decide⟩ = (⟨23,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13054,by decide⟩ = (⟨37,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13054_0_0j0
  · exact n13054_0_0j1
  · exact n13054_0_0j2
  · exact n13054_0_0j3
  · exact n13054_0_0j4
  · exact n13054_0_0j5
  · exact n13054_0_0j6
  · exact n13054_0_0j7
  · exact n13054_0_0j8
  · exact n13054_0_0j9
  · exact n13054_0_0j10
private theorem n13055_0_0j0 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13055_0_0v (by simp) n13055_0_0t0
private theorem n13055_0_0j1 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13055_0_0v (by simp) n13055_0_0t1
private theorem n13055_0_0j2 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13055_0_0v (by simp) n13055_0_0t2
private theorem n13055_0_0j3 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13055_0_0v (by simp) n13055_0_0t3
private theorem n13055_0_0j5 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13055_0_0v (by simp) n13055_0_0t5
private theorem n13055_0_0j6 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes185) n13055_0_0v (fun _ => activeSpan185) n13055_0_0t6
private theorem n13055_0_0j7 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13055_0_0v (by simp) n13055_0_0t7
private theorem n13055_0_0j8 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13055_0_0v (by simp) n13055_0_0t8
private theorem n13055_0_0j9 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13055_0_0v (by simp) n13055_0_0t9
private theorem n13055_0_0j4 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion200.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13055_valid endpointValue13056_valid endpointPass13055_4
private theorem n13055_0_0j10 : SpanFeatureComponent (atomOwner ⟨13055,by decide⟩) 185 (⟨37,40,by decide,by decide⟩ : ℚ) (⟨2501,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion353.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13055_valid endpointValue13056_valid endpointPass13055_10
theorem atomReplay13055 : Numerics.SpanFeatureBounds (atomOwner ⟨13055,by decide⟩) (atomSpan ⟨13055,by decide⟩) (atomLeft ⟨13055,by decide⟩) (atomRight ⟨13055,by decide⟩) := by
  have hs : atomSpan ⟨13055,by decide⟩ = 185 := by decide +kernel
  have hl : atomLeft ⟨13055,by decide⟩ = (⟨37,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13055,by decide⟩ = (⟨2501,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13055_0_0j0
  · exact n13055_0_0j1
  · exact n13055_0_0j2
  · exact n13055_0_0j3
  · exact n13055_0_0j4
  · exact n13055_0_0j5
  · exact n13055_0_0j6
  · exact n13055_0_0j7
  · exact n13055_0_0j8
  · exact n13055_0_0j9
  · exact n13055_0_0j10

theorem replayPart407 : CoversIndices AtomReplayed 13024 13056 := by
  refine coversIndices_of_fin (P := AtomReplayed) 13024 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay13024
  · intro h
    exact atomReplay13025
  · intro h
    exact atomReplay13026
  · intro h
    exact atomReplay13027
  · intro h
    exact atomReplay13028
  · intro h
    exact atomReplay13029
  · intro h
    exact atomReplay13030
  · intro h
    exact atomReplay13031
  · intro h
    exact atomReplay13032
  · intro h
    exact atomReplay13033
  · intro h
    exact atomReplay13034
  · intro h
    exact atomReplay13035
  · intro h
    exact atomReplay13036
  · intro h
    exact atomReplay13037
  · intro h
    exact atomReplay13038
  · intro h
    exact atomReplay13039
  · intro h
    exact atomReplay13040
  · intro h
    exact atomReplay13041
  · intro h
    exact atomReplay13042
  · intro h
    exact atomReplay13043
  · intro h
    exact atomReplay13044
  · intro h
    exact atomReplay13045
  · intro h
    exact atomReplay13046
  · intro h
    exact atomReplay13047
  · intro h
    exact atomReplay13048
  · intro h
    exact atomReplay13049
  · intro h
    exact atomReplay13050
  · intro h
    exact atomReplay13051
  · intro h
    exact atomReplay13052
  · intro h
    exact atomReplay13053
  · intro h
    exact atomReplay13054
  · intro h
    exact atomReplay13055
end Frankl.CertificateFeature
