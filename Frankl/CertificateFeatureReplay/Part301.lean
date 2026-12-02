import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part301
import Frankl.CertificateFeatureReplay.Part299
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9632_0_0j0 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9632_0_0v (by simp) n9632_0_0t0
private theorem n9632_0_0j1 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9632_0_0v (by simp) n9632_0_0t1
private theorem n9632_0_0j2 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9632_0_0v (by simp) n9632_0_0t2
private theorem n9632_0_0j3 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9632_0_0v (by simp) n9632_0_0t3
private theorem n9632_0_0j5 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9632_0_0v (by simp) n9632_0_0t5
private theorem n9632_0_0j6 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9632_0_0v (fun _ => activeSpan135) n9632_0_0t6
private theorem n9632_0_0j7 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9632_0_0v (by simp) n9632_0_0t7
private theorem n9632_0_0j8 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9632_0_0v (by simp) n9632_0_0t8
private theorem n9632_0_0j9 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9632_0_0v (by simp) n9632_0_0t9
private theorem n9632_0_0j4 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9632_valid endpointValue9633_valid endpointPass9632_4
private theorem n9632_0_0j10 : SpanFeatureComponent (atomOwner ⟨9632,by decide⟩) 135 (⟨12025069,17694720,by decide,by decide⟩ : ℚ) (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9632_valid endpointValue9633_valid endpointPass9632_10
theorem atomReplay9632 : Numerics.SpanFeatureBounds (atomOwner ⟨9632,by decide⟩) (atomSpan ⟨9632,by decide⟩) (atomLeft ⟨9632,by decide⟩) (atomRight ⟨9632,by decide⟩) := by
  have hs : atomSpan ⟨9632,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9632,by decide⟩ = (⟨12025069,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9632,by decide⟩ = (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9632_0_0j0
  · exact n9632_0_0j1
  · exact n9632_0_0j2
  · exact n9632_0_0j3
  · exact n9632_0_0j4
  · exact n9632_0_0j5
  · exact n9632_0_0j6
  · exact n9632_0_0j7
  · exact n9632_0_0j8
  · exact n9632_0_0j9
  · exact n9632_0_0j10
private theorem n9633_0_0j0 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9633_0_0v (by simp) n9633_0_0t0
private theorem n9633_0_0j1 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9633_0_0v (by simp) n9633_0_0t1
private theorem n9633_0_0j2 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9633_0_0v (by simp) n9633_0_0t2
private theorem n9633_0_0j3 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9633_0_0v (by simp) n9633_0_0t3
private theorem n9633_0_0j5 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9633_0_0v (by simp) n9633_0_0t5
private theorem n9633_0_0j6 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9633_0_0v (fun _ => activeSpan135) n9633_0_0t6
private theorem n9633_0_0j7 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9633_0_0v (by simp) n9633_0_0t7
private theorem n9633_0_0j8 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9633_0_0v (by simp) n9633_0_0t8
private theorem n9633_0_0j9 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9633_0_0v (by simp) n9633_0_0t9
private theorem n9633_0_0j4 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9633_valid endpointValue9634_valid endpointPass9633_4
private theorem n9633_0_0j10 : SpanFeatureComponent (atomOwner ⟨9633,by decide⟩) 135 (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9633_valid endpointValue9634_valid endpointPass9633_10
theorem atomReplay9633 : Numerics.SpanFeatureBounds (atomOwner ⟨9633,by decide⟩) (atomSpan ⟨9633,by decide⟩) (atomLeft ⟨9633,by decide⟩) (atomRight ⟨9633,by decide⟩) := by
  have hs : atomSpan ⟨9633,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9633,by decide⟩ = (⟨1140164213,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9633,by decide⟩ = (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9633_0_0j0
  · exact n9633_0_0j1
  · exact n9633_0_0j2
  · exact n9633_0_0j3
  · exact n9633_0_0j4
  · exact n9633_0_0j5
  · exact n9633_0_0j6
  · exact n9633_0_0j7
  · exact n9633_0_0j8
  · exact n9633_0_0j9
  · exact n9633_0_0j10
private theorem n9634_0_0j0 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9634_0_0v (by simp) n9634_0_0t0
private theorem n9634_0_0j1 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9634_0_0v (by simp) n9634_0_0t1
private theorem n9634_0_0j2 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9634_0_0v (by simp) n9634_0_0t2
private theorem n9634_0_0j3 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9634_0_0v (by simp) n9634_0_0t3
private theorem n9634_0_0j5 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9634_0_0v (by simp) n9634_0_0t5
private theorem n9634_0_0j6 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9634_0_0v (fun _ => activeSpan135) n9634_0_0t6
private theorem n9634_0_0j7 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9634_0_0v (by simp) n9634_0_0t7
private theorem n9634_0_0j8 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9634_0_0v (by simp) n9634_0_0t8
private theorem n9634_0_0j9 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9634_0_0v (by simp) n9634_0_0t9
private theorem n9634_0_0j4 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9634_valid endpointValue9635_valid endpointPass9634_4
private theorem n9634_0_0j10 : SpanFeatureComponent (atomOwner ⟨9634,by decide⟩) 135 (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9634_valid endpointValue9635_valid endpointPass9634_10
theorem atomReplay9634 : Numerics.SpanFeatureBounds (atomOwner ⟨9634,by decide⟩) (atomSpan ⟨9634,by decide⟩) (atomLeft ⟨9634,by decide⟩) (atomRight ⟨9634,by decide⟩) := by
  have hs : atomSpan ⟨9634,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9634,by decide⟩ = (⟨3848086171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9634,by decide⟩ = (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9634_0_0j0
  · exact n9634_0_0j1
  · exact n9634_0_0j2
  · exact n9634_0_0j3
  · exact n9634_0_0j4
  · exact n9634_0_0j5
  · exact n9634_0_0j6
  · exact n9634_0_0j7
  · exact n9634_0_0j8
  · exact n9634_0_0j9
  · exact n9634_0_0j10
private theorem n9635_0_0j0 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9635_0_0v (by simp) n9635_0_0t0
private theorem n9635_0_0j1 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9635_0_0v (by simp) n9635_0_0t1
private theorem n9635_0_0j2 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9635_0_0v (by simp) n9635_0_0t2
private theorem n9635_0_0j3 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9635_0_0v (by simp) n9635_0_0t3
private theorem n9635_0_0j5 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9635_0_0v (by simp) n9635_0_0t5
private theorem n9635_0_0j6 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9635_0_0v (fun _ => activeSpan135) n9635_0_0t6
private theorem n9635_0_0j7 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9635_0_0v (by simp) n9635_0_0t7
private theorem n9635_0_0j8 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9635_0_0v (by simp) n9635_0_0t8
private theorem n9635_0_0j9 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9635_0_0v (by simp) n9635_0_0t9
private theorem n9635_0_0j4 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9635_valid endpointValue9636_valid endpointPass9635_4
private theorem n9635_0_0j10 : SpanFeatureComponent (atomOwner ⟨9635,by decide⟩) 135 (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) (⟨17815507,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9635_valid endpointValue9636_valid endpointPass9635_10
theorem atomReplay9635 : Numerics.SpanFeatureBounds (atomOwner ⟨9635,by decide⟩) (atomSpan ⟨9635,by decide⟩) (atomLeft ⟨9635,by decide⟩) (atomRight ⟨9635,by decide⟩) := by
  have hs : atomSpan ⟨9635,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9635,by decide⟩ = (⟨6156988697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9635,by decide⟩ = (⟨17815507,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9635_0_0j0
  · exact n9635_0_0j1
  · exact n9635_0_0j2
  · exact n9635_0_0j3
  · exact n9635_0_0j4
  · exact n9635_0_0j5
  · exact n9635_0_0j6
  · exact n9635_0_0j7
  · exact n9635_0_0j8
  · exact n9635_0_0j9
  · exact n9635_0_0j10
private theorem n9636_0_0j0 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9636_0_0v (by simp) n9636_0_0t0
private theorem n9636_0_0j1 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9636_0_0v (by simp) n9636_0_0t1
private theorem n9636_0_0j2 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9636_0_0v (by simp) n9636_0_0t2
private theorem n9636_0_0j3 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9636_0_0v (by simp) n9636_0_0t3
private theorem n9636_0_0j5 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9636_0_0v (by simp) n9636_0_0t5
private theorem n9636_0_0j6 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9636_0_0v (fun _ => activeSpan135) n9636_0_0t6
private theorem n9636_0_0j7 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9636_0_0v (by simp) n9636_0_0t7
private theorem n9636_0_0j8 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9636_0_0v (by simp) n9636_0_0t8
private theorem n9636_0_0j9 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9636_0_0v (by simp) n9636_0_0t9
private theorem n9636_0_0j4 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9636_valid endpointValue9637_valid endpointPass9636_4
private theorem n9636_0_0j10 : SpanFeatureComponent (atomOwner ⟨9636,by decide⟩) 135 (⟨17815507,26214400,by decide,by decide⟩ : ℚ) (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9636_valid endpointValue9637_valid endpointPass9636_10
theorem atomReplay9636 : Numerics.SpanFeatureBounds (atomOwner ⟨9636,by decide⟩) (atomSpan ⟨9636,by decide⟩) (atomLeft ⟨9636,by decide⟩) (atomRight ⟨9636,by decide⟩) := by
  have hs : atomSpan ⟨9636,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9636,by decide⟩ = (⟨17815507,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9636,by decide⟩ = (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9636_0_0j0
  · exact n9636_0_0j1
  · exact n9636_0_0j2
  · exact n9636_0_0j3
  · exact n9636_0_0j4
  · exact n9636_0_0j5
  · exact n9636_0_0j6
  · exact n9636_0_0j7
  · exact n9636_0_0j8
  · exact n9636_0_0j9
  · exact n9636_0_0j10
private theorem n9637_0_0j0 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9637_0_0v (by simp) n9637_0_0t0
private theorem n9637_0_0j1 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9637_0_0v (by simp) n9637_0_0t1
private theorem n9637_0_0j2 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9637_0_0v (by simp) n9637_0_0t2
private theorem n9637_0_0j3 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9637_0_0v (by simp) n9637_0_0t3
private theorem n9637_0_0j5 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9637_0_0v (by simp) n9637_0_0t5
private theorem n9637_0_0j6 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9637_0_0v (fun _ => activeSpan135) n9637_0_0t6
private theorem n9637_0_0j7 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9637_0_0v (by simp) n9637_0_0t7
private theorem n9637_0_0j8 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9637_0_0v (by simp) n9637_0_0t8
private theorem n9637_0_0j9 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9637_0_0v (by simp) n9637_0_0t9
private theorem n9637_0_0j4 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9637_valid endpointValue9638_valid endpointPass9637_4
private theorem n9637_0_0j10 : SpanFeatureComponent (atomOwner ⟨9637,by decide⟩) 135 (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9637_valid endpointValue9638_valid endpointPass9637_10
theorem atomReplay9637 : Numerics.SpanFeatureBounds (atomOwner ⟨9637,by decide⟩) (atomSpan ⟨9637,by decide⟩) (atomLeft ⟨9637,by decide⟩) (atomRight ⟨9637,by decide⟩) := by
  have hs : atomSpan ⟨9637,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9637,by decide⟩ = (⟨6157089439,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9637,by decide⟩ = (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9637_0_0j0
  · exact n9637_0_0j1
  · exact n9637_0_0j2
  · exact n9637_0_0j3
  · exact n9637_0_0j4
  · exact n9637_0_0j5
  · exact n9637_0_0j6
  · exact n9637_0_0j7
  · exact n9637_0_0j8
  · exact n9637_0_0j9
  · exact n9637_0_0j10
private theorem n9638_0_0j0 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9638_0_0v (by simp) n9638_0_0t0
private theorem n9638_0_0j1 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9638_0_0v (by simp) n9638_0_0t1
private theorem n9638_0_0j2 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9638_0_0v (by simp) n9638_0_0t2
private theorem n9638_0_0j3 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9638_0_0v (by simp) n9638_0_0t3
private theorem n9638_0_0j5 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9638_0_0v (by simp) n9638_0_0t5
private theorem n9638_0_0j6 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9638_0_0v (fun _ => activeSpan135) n9638_0_0t6
private theorem n9638_0_0j7 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9638_0_0v (by simp) n9638_0_0t7
private theorem n9638_0_0j8 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9638_0_0v (by simp) n9638_0_0t8
private theorem n9638_0_0j9 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9638_0_0v (by simp) n9638_0_0t9
private theorem n9638_0_0j4 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9638_valid endpointValue9639_valid endpointPass9638_4
private theorem n9638_0_0j10 : SpanFeatureComponent (atomOwner ⟨9638,by decide⟩) 135 (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9638_valid endpointValue9639_valid endpointPass9638_10
theorem atomReplay9638 : Numerics.SpanFeatureBounds (atomOwner ⟨9638,by decide⟩) (atomSpan ⟨9638,by decide⟩) (atomLeft ⟨9638,by decide⟩) (atomRight ⟨9638,by decide⟩) := by
  have hs : atomSpan ⟨9638,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9638,by decide⟩ = (⟨3848212097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9638,by decide⟩ = (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9638_0_0j0
  · exact n9638_0_0j1
  · exact n9638_0_0j2
  · exact n9638_0_0j3
  · exact n9638_0_0j4
  · exact n9638_0_0j5
  · exact n9638_0_0j6
  · exact n9638_0_0j7
  · exact n9638_0_0j8
  · exact n9638_0_0j9
  · exact n9638_0_0j10
private theorem n9639_0_0j0 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9639_0_0v (by simp) n9639_0_0t0
private theorem n9639_0_0j1 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9639_0_0v (by simp) n9639_0_0t1
private theorem n9639_0_0j2 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9639_0_0v (by simp) n9639_0_0t2
private theorem n9639_0_0j3 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9639_0_0v (by simp) n9639_0_0t3
private theorem n9639_0_0j5 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9639_0_0v (by simp) n9639_0_0t5
private theorem n9639_0_0j6 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9639_0_0v (fun _ => activeSpan135) n9639_0_0t6
private theorem n9639_0_0j7 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9639_0_0v (by simp) n9639_0_0t7
private theorem n9639_0_0j8 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9639_0_0v (by simp) n9639_0_0t8
private theorem n9639_0_0j9 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9639_0_0v (by simp) n9639_0_0t9
private theorem n9639_0_0j4 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9639_valid endpointValue9640_valid endpointPass9639_4
private theorem n9639_0_0j10 : SpanFeatureComponent (atomOwner ⟨9639,by decide⟩) 135 (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) (⟨367,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9639_valid endpointValue9640_valid endpointPass9639_10
theorem atomReplay9639 : Numerics.SpanFeatureBounds (atomOwner ⟨9639,by decide⟩) (atomSpan ⟨9639,by decide⟩) (atomLeft ⟨9639,by decide⟩) (atomRight ⟨9639,by decide⟩) := by
  have hs : atomSpan ⟨9639,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9639,by decide⟩ = (⟨1140220179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9639,by decide⟩ = (⟨367,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9639_0_0j0
  · exact n9639_0_0j1
  · exact n9639_0_0j2
  · exact n9639_0_0j3
  · exact n9639_0_0j4
  · exact n9639_0_0j5
  · exact n9639_0_0j6
  · exact n9639_0_0j7
  · exact n9639_0_0j8
  · exact n9639_0_0j9
  · exact n9639_0_0j10
private theorem n9640_0_0j0 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9640_0_0v (by simp) n9640_0_0t0
private theorem n9640_0_0j1 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9640_0_0v (by simp) n9640_0_0t1
private theorem n9640_0_0j2 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9640_0_0v (by simp) n9640_0_0t2
private theorem n9640_0_0j3 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9640_0_0v (by simp) n9640_0_0t3
private theorem n9640_0_0j5 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9640_0_0v (by simp) n9640_0_0t5
private theorem n9640_0_0j6 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9640_0_0v (fun _ => activeSpan135) n9640_0_0t6
private theorem n9640_0_0j7 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9640_0_0v (by simp) n9640_0_0t7
private theorem n9640_0_0j8 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9640_0_0v (by simp) n9640_0_0t8
private theorem n9640_0_0j9 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9640_0_0v (by simp) n9640_0_0t9
private theorem n9640_0_0j4 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9640_valid endpointValue9641_valid endpointPass9640_4
private theorem n9640_0_0j10 : SpanFeatureComponent (atomOwner ⟨9640,by decide⟩) 135 (⟨367,540,by decide,by decide⟩ : ℚ) (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9640_valid endpointValue9641_valid endpointPass9640_10
theorem atomReplay9640 : Numerics.SpanFeatureBounds (atomOwner ⟨9640,by decide⟩) (atomSpan ⟨9640,by decide⟩) (atomLeft ⟨9640,by decide⟩) (atomRight ⟨9640,by decide⟩) := by
  have hs : atomSpan ⟨9640,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9640,by decide⟩ = (⟨367,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9640,by decide⟩ = (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9640_0_0j0
  · exact n9640_0_0j1
  · exact n9640_0_0j2
  · exact n9640_0_0j3
  · exact n9640_0_0j4
  · exact n9640_0_0j5
  · exact n9640_0_0j6
  · exact n9640_0_0j7
  · exact n9640_0_0j8
  · exact n9640_0_0j9
  · exact n9640_0_0j10
private theorem n9641_0_0j0 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9641_0_0v (by simp) n9641_0_0t0
private theorem n9641_0_0j1 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9641_0_0v (by simp) n9641_0_0t1
private theorem n9641_0_0j2 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9641_0_0v (by simp) n9641_0_0t2
private theorem n9641_0_0j3 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9641_0_0v (by simp) n9641_0_0t3
private theorem n9641_0_0j5 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9641_0_0v (by simp) n9641_0_0t5
private theorem n9641_0_0j6 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9641_0_0v (fun _ => activeSpan135) n9641_0_0t6
private theorem n9641_0_0j7 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9641_0_0v (by simp) n9641_0_0t7
private theorem n9641_0_0j8 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9641_0_0v (by simp) n9641_0_0t8
private theorem n9641_0_0j9 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9641_0_0v (by simp) n9641_0_0t9
private theorem n9641_0_0j4 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9641_valid endpointValue9642_valid endpointPass9641_4
private theorem n9641_0_0j10 : SpanFeatureComponent (atomOwner ⟨9641,by decide⟩) 135 (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) (⟨5701237,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9641_valid endpointValue9642_valid endpointPass9641_10
theorem atomReplay9641 : Numerics.SpanFeatureBounds (atomOwner ⟨9641,by decide⟩) (atomSpan ⟨9641,by decide⟩) (atomLeft ⟨9641,by decide⟩) (atomRight ⟨9641,by decide⟩) := by
  have hs : atomSpan ⟨9641,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9641,by decide⟩ = (⟨30786436351,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9641,by decide⟩ = (⟨5701237,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9641_0_0j0
  · exact n9641_0_0j1
  · exact n9641_0_0j2
  · exact n9641_0_0j3
  · exact n9641_0_0j4
  · exact n9641_0_0j5
  · exact n9641_0_0j6
  · exact n9641_0_0j7
  · exact n9641_0_0j8
  · exact n9641_0_0j9
  · exact n9641_0_0j10
private theorem n9642_0_0j0 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9642_0_0v (by simp) n9642_0_0t0
private theorem n9642_0_0j1 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9642_0_0v (by simp) n9642_0_0t1
private theorem n9642_0_0j2 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9642_0_0v (by simp) n9642_0_0t2
private theorem n9642_0_0j3 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9642_0_0v (by simp) n9642_0_0t3
private theorem n9642_0_0j5 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9642_0_0v (by simp) n9642_0_0t5
private theorem n9642_0_0j6 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9642_0_0v (fun _ => activeSpan135) n9642_0_0t6
private theorem n9642_0_0j7 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9642_0_0v (by simp) n9642_0_0t7
private theorem n9642_0_0j8 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9642_0_0v (by simp) n9642_0_0t8
private theorem n9642_0_0j9 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9642_0_0v (by simp) n9642_0_0t9
private theorem n9642_0_0j4 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9642_valid endpointValue9643_valid endpointPass9642_4
private theorem n9642_0_0j10 : SpanFeatureComponent (atomOwner ⟨9642,by decide⟩) 135 (⟨5701237,8388608,by decide,by decide⟩ : ℚ) (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9642_valid endpointValue9643_valid endpointPass9642_10
theorem atomReplay9642 : Numerics.SpanFeatureBounds (atomOwner ⟨9642,by decide⟩) (atomSpan ⟨9642,by decide⟩) (atomLeft ⟨9642,by decide⟩) (atomRight ⟨9642,by decide⟩) := by
  have hs : atomSpan ⟨9642,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9642,by decide⟩ = (⟨5701237,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9642,by decide⟩ = (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9642_0_0j0
  · exact n9642_0_0j1
  · exact n9642_0_0j2
  · exact n9642_0_0j3
  · exact n9642_0_0j4
  · exact n9642_0_0j5
  · exact n9642_0_0j6
  · exact n9642_0_0j7
  · exact n9642_0_0j8
  · exact n9642_0_0j9
  · exact n9642_0_0j10
private theorem n9643_0_0j0 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9643_0_0v (by simp) n9643_0_0t0
private theorem n9643_0_0j1 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9643_0_0v (by simp) n9643_0_0t1
private theorem n9643_0_0j2 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9643_0_0v (by simp) n9643_0_0t2
private theorem n9643_0_0j3 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9643_0_0v (by simp) n9643_0_0t3
private theorem n9643_0_0j5 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9643_0_0v (by simp) n9643_0_0t5
private theorem n9643_0_0j6 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9643_0_0v (fun _ => activeSpan135) n9643_0_0t6
private theorem n9643_0_0j7 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9643_0_0v (by simp) n9643_0_0t7
private theorem n9643_0_0j8 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9643_0_0v (by simp) n9643_0_0t8
private theorem n9643_0_0j9 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9643_0_0v (by simp) n9643_0_0t9
private theorem n9643_0_0j4 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9643_valid endpointValue9644_valid endpointPass9643_4
private theorem n9643_0_0j10 : SpanFeatureComponent (atomOwner ⟨9643,by decide⟩) 135 (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) (⟨481049407,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9643_valid endpointValue9644_valid endpointPass9643_10
theorem atomReplay9643 : Numerics.SpanFeatureBounds (atomOwner ⟨9643,by decide⟩) (atomSpan ⟨9643,by decide⟩) (atomLeft ⟨9643,by decide⟩) (atomRight ⟨9643,by decide⟩) := by
  have hs : atomSpan ⟨9643,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9643,by decide⟩ = (⟨30786921701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9643,by decide⟩ = (⟨481049407,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9643_0_0j0
  · exact n9643_0_0j1
  · exact n9643_0_0j2
  · exact n9643_0_0j3
  · exact n9643_0_0j4
  · exact n9643_0_0j5
  · exact n9643_0_0j6
  · exact n9643_0_0j7
  · exact n9643_0_0j8
  · exact n9643_0_0j9
  · exact n9643_0_0j10
private theorem n9644_0_0j0 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9644_0_0v (by simp) n9644_0_0t0
private theorem n9644_0_0j1 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9644_0_0v (by simp) n9644_0_0t1
private theorem n9644_0_0j2 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9644_0_0v (by simp) n9644_0_0t2
private theorem n9644_0_0j3 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9644_0_0v (by simp) n9644_0_0t3
private theorem n9644_0_0j5 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9644_0_0v (by simp) n9644_0_0t5
private theorem n9644_0_0j6 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9644_0_0v (fun _ => activeSpan135) n9644_0_0t6
private theorem n9644_0_0j7 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9644_0_0v (by simp) n9644_0_0t7
private theorem n9644_0_0j8 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9644_0_0v (by simp) n9644_0_0t8
private theorem n9644_0_0j9 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9644_0_0v (by simp) n9644_0_0t9
private theorem n9644_0_0j4 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9644_valid endpointValue9645_valid endpointPass9644_4
private theorem n9644_0_0j10 : SpanFeatureComponent (atomOwner ⟨9644,by decide⟩) 135 (⟨481049407,707788800,by decide,by decide⟩ : ℚ) (⟨228054821,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9644_valid endpointValue9645_valid endpointPass9644_10
theorem atomReplay9644 : Numerics.SpanFeatureBounds (atomOwner ⟨9644,by decide⟩) (atomSpan ⟨9644,by decide⟩) (atomLeft ⟨9644,by decide⟩) (atomRight ⟨9644,by decide⟩) := by
  have hs : atomSpan ⟨9644,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9644,by decide⟩ = (⟨481049407,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9644,by decide⟩ = (⟨228054821,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9644_0_0j0
  · exact n9644_0_0j1
  · exact n9644_0_0j2
  · exact n9644_0_0j3
  · exact n9644_0_0j4
  · exact n9644_0_0j5
  · exact n9644_0_0j6
  · exact n9644_0_0j7
  · exact n9644_0_0j8
  · exact n9644_0_0j9
  · exact n9644_0_0j10
private theorem n9645_0_0j0 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9645_0_0v (by simp) n9645_0_0t0
private theorem n9645_0_0j1 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9645_0_0v (by simp) n9645_0_0t1
private theorem n9645_0_0j2 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9645_0_0v (by simp) n9645_0_0t2
private theorem n9645_0_0j3 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9645_0_0v (by simp) n9645_0_0t3
private theorem n9645_0_0j5 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9645_0_0v (by simp) n9645_0_0t5
private theorem n9645_0_0j6 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9645_0_0v (fun _ => activeSpan135) n9645_0_0t6
private theorem n9645_0_0j7 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9645_0_0v (by simp) n9645_0_0t7
private theorem n9645_0_0j8 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9645_0_0v (by simp) n9645_0_0t8
private theorem n9645_0_0j9 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9645_0_0v (by simp) n9645_0_0t9
private theorem n9645_0_0j4 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9645_valid endpointValue9646_valid endpointPass9645_4
private theorem n9645_0_0j10 : SpanFeatureComponent (atomOwner ⟨9645,by decide⟩) 135 (⟨228054821,335544320,by decide,by decide⟩ : ℚ) (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9645_valid endpointValue9646_valid endpointPass9645_10
theorem atomReplay9645 : Numerics.SpanFeatureBounds (atomOwner ⟨9645,by decide⟩) (atomSpan ⟨9645,by decide⟩) (atomLeft ⟨9645,by decide⟩) (atomRight ⟨9645,by decide⟩) := by
  have hs : atomSpan ⟨9645,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9645,by decide⟩ = (⟨228054821,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9645,by decide⟩ = (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9645_0_0j0
  · exact n9645_0_0j1
  · exact n9645_0_0j2
  · exact n9645_0_0j3
  · exact n9645_0_0j4
  · exact n9645_0_0j5
  · exact n9645_0_0j6
  · exact n9645_0_0j7
  · exact n9645_0_0j8
  · exact n9645_0_0j9
  · exact n9645_0_0j10
private theorem n9646_0_0j0 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9646_0_0v (by simp) n9646_0_0t0
private theorem n9646_0_0j1 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9646_0_0v (by simp) n9646_0_0t1
private theorem n9646_0_0j2 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9646_0_0v (by simp) n9646_0_0t2
private theorem n9646_0_0j3 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9646_0_0v (by simp) n9646_0_0t3
private theorem n9646_0_0j5 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9646_0_0v (by simp) n9646_0_0t5
private theorem n9646_0_0j6 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9646_0_0v (fun _ => activeSpan135) n9646_0_0t6
private theorem n9646_0_0j7 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9646_0_0v (by simp) n9646_0_0t7
private theorem n9646_0_0j8 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9646_0_0v (by simp) n9646_0_0t8
private theorem n9646_0_0j9 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9646_0_0v (by simp) n9646_0_0t9
private theorem n9646_0_0j4 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9646_valid endpointValue9647_valid endpointPass9646_4
private theorem n9646_0_0j10 : SpanFeatureComponent (atomOwner ⟨9646,by decide⟩) 135 (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9646_valid endpointValue9647_valid endpointPass9646_10
theorem atomReplay9646 : Numerics.SpanFeatureBounds (atomOwner ⟨9646,by decide⟩) (atomSpan ⟨9646,by decide⟩) (atomLeft ⟨9646,by decide⟩) (atomRight ⟨9646,by decide⟩) := by
  have hs : atomSpan ⟨9646,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9646,by decide⟩ = (⟨3848454757,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9646,by decide⟩ = (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9646_0_0j0
  · exact n9646_0_0j1
  · exact n9646_0_0j2
  · exact n9646_0_0j3
  · exact n9646_0_0j4
  · exact n9646_0_0j5
  · exact n9646_0_0j6
  · exact n9646_0_0j7
  · exact n9646_0_0j8
  · exact n9646_0_0j9
  · exact n9646_0_0j10
private theorem n9647_0_0j0 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9647_0_0v (by simp) n9647_0_0t0
private theorem n9647_0_0j1 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9647_0_0v (by simp) n9647_0_0t1
private theorem n9647_0_0j2 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9647_0_0v (by simp) n9647_0_0t2
private theorem n9647_0_0j3 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9647_0_0v (by simp) n9647_0_0t3
private theorem n9647_0_0j5 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9647_0_0v (by simp) n9647_0_0t5
private theorem n9647_0_0j6 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9647_0_0v (fun _ => activeSpan135) n9647_0_0t6
private theorem n9647_0_0j7 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9647_0_0v (by simp) n9647_0_0t7
private theorem n9647_0_0j8 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9647_0_0v (by simp) n9647_0_0t8
private theorem n9647_0_0j9 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9647_0_0v (by simp) n9647_0_0t9
private theorem n9647_0_0j4 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9647_valid endpointValue9648_valid endpointPass9647_4
private theorem n9647_0_0j10 : SpanFeatureComponent (atomOwner ⟨9647,by decide⟩) 135 (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) (⟨2227149,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9647_valid endpointValue9648_valid endpointPass9647_10
theorem atomReplay9647 : Numerics.SpanFeatureBounds (atomOwner ⟨9647,by decide⟩) (atomSpan ⟨9647,by decide⟩) (atomLeft ⟨9647,by decide⟩) (atomRight ⟨9647,by decide⟩) := by
  have hs : atomSpan ⟨9647,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9647,by decide⟩ = (⟨6157574741,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9647,by decide⟩ = (⟨2227149,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9647_0_0j0
  · exact n9647_0_0j1
  · exact n9647_0_0j2
  · exact n9647_0_0j3
  · exact n9647_0_0j4
  · exact n9647_0_0j5
  · exact n9647_0_0j6
  · exact n9647_0_0j7
  · exact n9647_0_0j8
  · exact n9647_0_0j9
  · exact n9647_0_0j10
private theorem n9648_0_0j0 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9648_0_0v (by simp) n9648_0_0t0
private theorem n9648_0_0j1 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9648_0_0v (by simp) n9648_0_0t1
private theorem n9648_0_0j2 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9648_0_0v (by simp) n9648_0_0t2
private theorem n9648_0_0j3 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9648_0_0v (by simp) n9648_0_0t3
private theorem n9648_0_0j5 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9648_0_0v (by simp) n9648_0_0t5
private theorem n9648_0_0j6 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9648_0_0v (fun _ => activeSpan135) n9648_0_0t6
private theorem n9648_0_0j7 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9648_0_0v (by simp) n9648_0_0t7
private theorem n9648_0_0j8 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9648_0_0v (by simp) n9648_0_0t8
private theorem n9648_0_0j9 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9648_0_0v (by simp) n9648_0_0t9
private theorem n9648_0_0j4 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9648_valid endpointValue9649_valid endpointPass9648_4
private theorem n9648_0_0j10 : SpanFeatureComponent (atomOwner ⟨9648,by decide⟩) 135 (⟨2227149,3276800,by decide,by decide⟩ : ℚ) (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9648_valid endpointValue9649_valid endpointPass9648_10
theorem atomReplay9648 : Numerics.SpanFeatureBounds (atomOwner ⟨9648,by decide⟩) (atomSpan ⟨9648,by decide⟩) (atomLeft ⟨9648,by decide⟩) (atomRight ⟨9648,by decide⟩) := by
  have hs : atomSpan ⟨9648,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9648,by decide⟩ = (⟨2227149,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9648,by decide⟩ = (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9648_0_0j0
  · exact n9648_0_0j1
  · exact n9648_0_0j2
  · exact n9648_0_0j3
  · exact n9648_0_0j4
  · exact n9648_0_0j5
  · exact n9648_0_0j6
  · exact n9648_0_0j7
  · exact n9648_0_0j8
  · exact n9648_0_0j9
  · exact n9648_0_0j10
private theorem n9649_0_0j0 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9649_0_0v (by simp) n9649_0_0t0
private theorem n9649_0_0j1 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9649_0_0v (by simp) n9649_0_0t1
private theorem n9649_0_0j2 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9649_0_0v (by simp) n9649_0_0t2
private theorem n9649_0_0j3 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9649_0_0v (by simp) n9649_0_0t3
private theorem n9649_0_0j5 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9649_0_0v (by simp) n9649_0_0t5
private theorem n9649_0_0j6 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9649_0_0v (fun _ => activeSpan135) n9649_0_0t6
private theorem n9649_0_0j7 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9649_0_0v (by simp) n9649_0_0t7
private theorem n9649_0_0j8 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9649_0_0v (by simp) n9649_0_0t8
private theorem n9649_0_0j9 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9649_0_0v (by simp) n9649_0_0t9
private theorem n9649_0_0j4 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9649_valid endpointValue9650_valid endpointPass9649_4
private theorem n9649_0_0j10 : SpanFeatureComponent (atomOwner ⟨9649,by decide⟩) 135 (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9649_valid endpointValue9650_valid endpointPass9649_10
theorem atomReplay9649 : Numerics.SpanFeatureBounds (atomOwner ⟨9649,by decide⟩) (atomSpan ⟨9649,by decide⟩) (atomLeft ⟨9649,by decide⟩) (atomRight ⟨9649,by decide⟩) := by
  have hs : atomSpan ⟨9649,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9649,by decide⟩ = (⟨30788340263,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9649,by decide⟩ = (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9649_0_0j0
  · exact n9649_0_0j1
  · exact n9649_0_0j2
  · exact n9649_0_0j3
  · exact n9649_0_0j4
  · exact n9649_0_0j5
  · exact n9649_0_0j6
  · exact n9649_0_0j7
  · exact n9649_0_0j8
  · exact n9649_0_0j9
  · exact n9649_0_0j10
private theorem n9650_0_0j0 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9650_0_0v (by simp) n9650_0_0t0
private theorem n9650_0_0j1 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9650_0_0v (by simp) n9650_0_0t1
private theorem n9650_0_0j2 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9650_0_0v (by simp) n9650_0_0t2
private theorem n9650_0_0j3 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9650_0_0v (by simp) n9650_0_0t3
private theorem n9650_0_0j5 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9650_0_0v (by simp) n9650_0_0t5
private theorem n9650_0_0j6 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9650_0_0v (fun _ => activeSpan135) n9650_0_0t6
private theorem n9650_0_0j7 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9650_0_0v (by simp) n9650_0_0t7
private theorem n9650_0_0j8 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9650_0_0v (by simp) n9650_0_0t8
private theorem n9650_0_0j9 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9650_0_0v (by simp) n9650_0_0t9
private theorem n9650_0_0j4 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9650_valid endpointValue9651_valid endpointPass9650_4
private theorem n9650_0_0j10 : SpanFeatureComponent (atomOwner ⟨9650,by decide⟩) 135 (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9650_valid endpointValue9651_valid endpointPass9650_10
theorem atomReplay9650 : Numerics.SpanFeatureBounds (atomOwner ⟨9650,by decide⟩) (atomSpan ⟨9650,by decide⟩) (atomLeft ⟨9650,by decide⟩) (atomRight ⟨9650,by decide⟩) := by
  have hs : atomSpan ⟨9650,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9650,by decide⟩ = (⟨769714279,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9650,by decide⟩ = (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9650_0_0j0
  · exact n9650_0_0j1
  · exact n9650_0_0j2
  · exact n9650_0_0j3
  · exact n9650_0_0j4
  · exact n9650_0_0j5
  · exact n9650_0_0j6
  · exact n9650_0_0j7
  · exact n9650_0_0j8
  · exact n9650_0_0j9
  · exact n9650_0_0j10
private theorem n9651_0_0j0 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9651_0_0v (by simp) n9651_0_0t0
private theorem n9651_0_0j1 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9651_0_0v (by simp) n9651_0_0t1
private theorem n9651_0_0j2 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9651_0_0v (by simp) n9651_0_0t2
private theorem n9651_0_0j3 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9651_0_0v (by simp) n9651_0_0t3
private theorem n9651_0_0j5 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9651_0_0v (by simp) n9651_0_0t5
private theorem n9651_0_0j6 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9651_0_0v (fun _ => activeSpan135) n9651_0_0t6
private theorem n9651_0_0j7 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9651_0_0v (by simp) n9651_0_0t7
private theorem n9651_0_0j8 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9651_0_0v (by simp) n9651_0_0t8
private theorem n9651_0_0j9 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9651_0_0v (by simp) n9651_0_0t9
private theorem n9651_0_0j4 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9651_valid endpointValue9652_valid endpointPass9651_4
private theorem n9651_0_0j10 : SpanFeatureComponent (atomOwner ⟨9651,by decide⟩) 135 (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) (⟨96215713,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9651_valid endpointValue9652_valid endpointPass9651_10
theorem atomReplay9651 : Numerics.SpanFeatureBounds (atomOwner ⟨9651,by decide⟩) (atomSpan ⟨9651,by decide⟩) (atomLeft ⟨9651,by decide⟩) (atomRight ⟨9651,by decide⟩) := by
  have hs : atomSpan ⟨9651,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9651,by decide⟩ = (⟨1140325943,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9651,by decide⟩ = (⟨96215713,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9651_0_0j0
  · exact n9651_0_0j1
  · exact n9651_0_0j2
  · exact n9651_0_0j3
  · exact n9651_0_0j4
  · exact n9651_0_0j5
  · exact n9651_0_0j6
  · exact n9651_0_0j7
  · exact n9651_0_0j8
  · exact n9651_0_0j9
  · exact n9651_0_0j10
private theorem n9652_0_0j0 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9652_0_0v (by simp) n9652_0_0t0
private theorem n9652_0_0j1 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9652_0_0v (by simp) n9652_0_0t1
private theorem n9652_0_0j2 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9652_0_0v (by simp) n9652_0_0t2
private theorem n9652_0_0j3 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9652_0_0v (by simp) n9652_0_0t3
private theorem n9652_0_0j5 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9652_0_0v (by simp) n9652_0_0t5
private theorem n9652_0_0j6 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9652_0_0v (fun _ => activeSpan135) n9652_0_0t6
private theorem n9652_0_0j7 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9652_0_0v (by simp) n9652_0_0t7
private theorem n9652_0_0j8 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9652_0_0v (by simp) n9652_0_0t8
private theorem n9652_0_0j9 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9652_0_0v (by simp) n9652_0_0t9
private theorem n9652_0_0j4 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9652_valid endpointValue9653_valid endpointPass9652_4
private theorem n9652_0_0j10 : SpanFeatureComponent (atomOwner ⟨9652,by decide⟩) 135 (⟨96215713,141557760,by decide,by decide⟩ : ℚ) (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9652_valid endpointValue9653_valid endpointPass9652_10
theorem atomReplay9652 : Numerics.SpanFeatureBounds (atomOwner ⟨9652,by decide⟩) (atomSpan ⟨9652,by decide⟩) (atomLeft ⟨9652,by decide⟩) (atomRight ⟨9652,by decide⟩) := by
  have hs : atomSpan ⟨9652,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9652,by decide⟩ = (⟨96215713,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9652,by decide⟩ = (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9652_0_0j0
  · exact n9652_0_0j1
  · exact n9652_0_0j2
  · exact n9652_0_0j3
  · exact n9652_0_0j4
  · exact n9652_0_0j5
  · exact n9652_0_0j6
  · exact n9652_0_0j7
  · exact n9652_0_0j8
  · exact n9652_0_0j9
  · exact n9652_0_0j10
private theorem n9653_0_0j0 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9653_0_0v (by simp) n9653_0_0t0
private theorem n9653_0_0j1 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9653_0_0v (by simp) n9653_0_0t1
private theorem n9653_0_0j2 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9653_0_0v (by simp) n9653_0_0t2
private theorem n9653_0_0j3 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9653_0_0v (by simp) n9653_0_0t3
private theorem n9653_0_0j5 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9653_0_0v (by simp) n9653_0_0t5
private theorem n9653_0_0j6 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9653_0_0v (fun _ => activeSpan135) n9653_0_0t6
private theorem n9653_0_0j7 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9653_0_0v (by simp) n9653_0_0t7
private theorem n9653_0_0j8 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9653_0_0v (by simp) n9653_0_0t8
private theorem n9653_0_0j9 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9653_0_0v (by simp) n9653_0_0t9
private theorem n9653_0_0j4 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9653_valid endpointValue9654_valid endpointPass9653_4
private theorem n9653_0_0j10 : SpanFeatureComponent (atomOwner ⟨9653,by decide⟩) 135 (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) (⟨142543883,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9653_valid endpointValue9654_valid endpointPass9653_10
theorem atomReplay9653 : Numerics.SpanFeatureBounds (atomOwner ⟨9653,by decide⟩) (atomSpan ⟨9653,by decide⟩) (atomLeft ⟨9653,by decide⟩) (atomRight ⟨9653,by decide⟩) := by
  have hs : atomSpan ⟨9653,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9653,by decide⟩ = (⟨30789254251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9653,by decide⟩ = (⟨142543883,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9653_0_0j0
  · exact n9653_0_0j1
  · exact n9653_0_0j2
  · exact n9653_0_0j3
  · exact n9653_0_0j4
  · exact n9653_0_0j5
  · exact n9653_0_0j6
  · exact n9653_0_0j7
  · exact n9653_0_0j8
  · exact n9653_0_0j9
  · exact n9653_0_0j10
private theorem n9654_0_0j0 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9654_0_0v (by simp) n9654_0_0t0
private theorem n9654_0_0j1 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9654_0_0v (by simp) n9654_0_0t1
private theorem n9654_0_0j2 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9654_0_0v (by simp) n9654_0_0t2
private theorem n9654_0_0j3 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9654_0_0v (by simp) n9654_0_0t3
private theorem n9654_0_0j5 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9654_0_0v (by simp) n9654_0_0t5
private theorem n9654_0_0j6 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9654_0_0v (fun _ => activeSpan135) n9654_0_0t6
private theorem n9654_0_0j7 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9654_0_0v (by simp) n9654_0_0t7
private theorem n9654_0_0j8 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9654_0_0v (by simp) n9654_0_0t8
private theorem n9654_0_0j9 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9654_0_0v (by simp) n9654_0_0t9
private theorem n9654_0_0j4 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9654_valid endpointValue9655_valid endpointPass9654_4
private theorem n9654_0_0j10 : SpanFeatureComponent (atomOwner ⟨9654,by decide⟩) 135 (⟨142543883,209715200,by decide,by decide⟩ : ℚ) (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9654_valid endpointValue9655_valid endpointPass9654_10
theorem atomReplay9654 : Numerics.SpanFeatureBounds (atomOwner ⟨9654,by decide⟩) (atomSpan ⟨9654,by decide⟩) (atomLeft ⟨9654,by decide⟩) (atomRight ⟨9654,by decide⟩) := by
  have hs : atomSpan ⟨9654,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9654,by decide⟩ = (⟨142543883,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9654,by decide⟩ = (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9654_0_0j0
  · exact n9654_0_0j1
  · exact n9654_0_0j2
  · exact n9654_0_0j3
  · exact n9654_0_0j4
  · exact n9654_0_0j5
  · exact n9654_0_0j6
  · exact n9654_0_0j7
  · exact n9654_0_0j8
  · exact n9654_0_0j9
  · exact n9654_0_0j10
private theorem n9655_0_0j0 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9655_0_0v (by simp) n9655_0_0t0
private theorem n9655_0_0j1 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9655_0_0v (by simp) n9655_0_0t1
private theorem n9655_0_0j2 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9655_0_0v (by simp) n9655_0_0t2
private theorem n9655_0_0j3 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9655_0_0v (by simp) n9655_0_0t3
private theorem n9655_0_0j5 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9655_0_0v (by simp) n9655_0_0t5
private theorem n9655_0_0j6 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9655_0_0v (fun _ => activeSpan135) n9655_0_0t6
private theorem n9655_0_0j7 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9655_0_0v (by simp) n9655_0_0t7
private theorem n9655_0_0j8 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9655_0_0v (by simp) n9655_0_0t8
private theorem n9655_0_0j9 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9655_0_0v (by simp) n9655_0_0t9
private theorem n9655_0_0j4 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9655_valid endpointValue9656_valid endpointPass9655_4
private theorem n9655_0_0j10 : SpanFeatureComponent (atomOwner ⟨9655,by decide⟩) 135 (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) (⟨7517071,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9655_valid endpointValue9656_valid endpointPass9655_10
theorem atomReplay9655 : Numerics.SpanFeatureBounds (atomOwner ⟨9655,by decide⟩) (atomSpan ⟨9655,by decide⟩) (atomLeft ⟨9655,by decide⟩) (atomRight ⟨9655,by decide⟩) := by
  have hs : atomSpan ⟨9655,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9655,by decide⟩ = (⟨6157940317,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9655,by decide⟩ = (⟨7517071,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9655_0_0j0
  · exact n9655_0_0j1
  · exact n9655_0_0j2
  · exact n9655_0_0j3
  · exact n9655_0_0j4
  · exact n9655_0_0j5
  · exact n9655_0_0j6
  · exact n9655_0_0j7
  · exact n9655_0_0j8
  · exact n9655_0_0j9
  · exact n9655_0_0j10
private theorem n9656_0_0j0 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9656_0_0v (by simp) n9656_0_0t0
private theorem n9656_0_0j1 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9656_0_0v (by simp) n9656_0_0t1
private theorem n9656_0_0j2 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9656_0_0v (by simp) n9656_0_0t2
private theorem n9656_0_0j3 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9656_0_0v (by simp) n9656_0_0t3
private theorem n9656_0_0j5 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9656_0_0v (by simp) n9656_0_0t5
private theorem n9656_0_0j6 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9656_0_0v (fun _ => activeSpan135) n9656_0_0t6
private theorem n9656_0_0j7 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9656_0_0v (by simp) n9656_0_0t7
private theorem n9656_0_0j8 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9656_0_0v (by simp) n9656_0_0t8
private theorem n9656_0_0j9 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9656_0_0v (by simp) n9656_0_0t9
private theorem n9656_0_0j4 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9656_valid endpointValue9657_valid endpointPass9656_4
private theorem n9656_0_0j10 : SpanFeatureComponent (atomOwner ⟨9656,by decide⟩) 135 (⟨7517071,11059200,by decide,by decide⟩ : ℚ) (⟨228075129,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9656_valid endpointValue9657_valid endpointPass9656_10
theorem atomReplay9656 : Numerics.SpanFeatureBounds (atomOwner ⟨9656,by decide⟩) (atomSpan ⟨9656,by decide⟩) (atomLeft ⟨9656,by decide⟩) (atomRight ⟨9656,by decide⟩) := by
  have hs : atomSpan ⟨9656,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9656,by decide⟩ = (⟨7517071,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9656,by decide⟩ = (⟨228075129,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9656_0_0j0
  · exact n9656_0_0j1
  · exact n9656_0_0j2
  · exact n9656_0_0j3
  · exact n9656_0_0j4
  · exact n9656_0_0j5
  · exact n9656_0_0j6
  · exact n9656_0_0j7
  · exact n9656_0_0j8
  · exact n9656_0_0j9
  · exact n9656_0_0j10
private theorem n9657_0_0j0 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9657_0_0v (by simp) n9657_0_0t0
private theorem n9657_0_0j1 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9657_0_0v (by simp) n9657_0_0t1
private theorem n9657_0_0j2 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9657_0_0v (by simp) n9657_0_0t2
private theorem n9657_0_0j3 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9657_0_0v (by simp) n9657_0_0t3
private theorem n9657_0_0j5 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9657_0_0v (by simp) n9657_0_0t5
private theorem n9657_0_0j6 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9657_0_0v (fun _ => activeSpan135) n9657_0_0t6
private theorem n9657_0_0j7 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9657_0_0v (by simp) n9657_0_0t7
private theorem n9657_0_0j8 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9657_0_0v (by simp) n9657_0_0t8
private theorem n9657_0_0j9 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9657_0_0v (by simp) n9657_0_0t9
private theorem n9657_0_0j4 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9657_valid endpointValue9658_valid endpointPass9657_4
private theorem n9657_0_0j10 : SpanFeatureComponent (atomOwner ⟨9657,by decide⟩) 135 (⟨228075129,335544320,by decide,by decide⟩ : ℚ) (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9657_valid endpointValue9658_valid endpointPass9657_10
theorem atomReplay9657 : Numerics.SpanFeatureBounds (atomOwner ⟨9657,by decide⟩) (atomSpan ⟨9657,by decide⟩) (atomLeft ⟨9657,by decide⟩) (atomRight ⟨9657,by decide⟩) := by
  have hs : atomSpan ⟨9657,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9657,by decide⟩ = (⟨228075129,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9657,by decide⟩ = (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9657_0_0j0
  · exact n9657_0_0j1
  · exact n9657_0_0j2
  · exact n9657_0_0j3
  · exact n9657_0_0j4
  · exact n9657_0_0j5
  · exact n9657_0_0j6
  · exact n9657_0_0j7
  · exact n9657_0_0j8
  · exact n9657_0_0j9
  · exact n9657_0_0j10
private theorem n9658_0_0j0 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9658_0_0v (by simp) n9658_0_0t0
private theorem n9658_0_0j1 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9658_0_0v (by simp) n9658_0_0t1
private theorem n9658_0_0j2 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9658_0_0v (by simp) n9658_0_0t2
private theorem n9658_0_0j3 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9658_0_0v (by simp) n9658_0_0t3
private theorem n9658_0_0j5 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9658_0_0v (by simp) n9658_0_0t5
private theorem n9658_0_0j6 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9658_0_0v (fun _ => activeSpan135) n9658_0_0t6
private theorem n9658_0_0j7 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9658_0_0v (by simp) n9658_0_0t7
private theorem n9658_0_0j8 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9658_0_0v (by simp) n9658_0_0t8
private theorem n9658_0_0j9 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9658_0_0v (by simp) n9658_0_0t9
private theorem n9658_0_0j4 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9658_valid endpointValue9659_valid endpointPass9658_4
private theorem n9658_0_0j10 : SpanFeatureComponent (atomOwner ⟨9658,by decide⟩) 135 (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9658_valid endpointValue9659_valid endpointPass9658_10
theorem atomReplay9658 : Numerics.SpanFeatureBounds (atomOwner ⟨9658,by decide⟩) (atomSpan ⟨9658,by decide⟩) (atomLeft ⟨9658,by decide⟩) (atomRight ⟨9658,by decide⟩) := by
  have hs : atomSpan ⟨9658,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9658,by decide⟩ = (⟨3848795047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9658,by decide⟩ = (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9658_0_0j0
  · exact n9658_0_0j1
  · exact n9658_0_0j2
  · exact n9658_0_0j3
  · exact n9658_0_0j4
  · exact n9658_0_0j5
  · exact n9658_0_0j6
  · exact n9658_0_0j7
  · exact n9658_0_0j8
  · exact n9658_0_0j9
  · exact n9658_0_0j10
private theorem n9659_0_0j0 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9659_0_0v (by simp) n9659_0_0t0
private theorem n9659_0_0j1 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9659_0_0v (by simp) n9659_0_0t1
private theorem n9659_0_0j2 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9659_0_0v (by simp) n9659_0_0t2
private theorem n9659_0_0j3 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9659_0_0v (by simp) n9659_0_0t3
private theorem n9659_0_0j5 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9659_0_0v (by simp) n9659_0_0t5
private theorem n9659_0_0j6 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9659_0_0v (fun _ => activeSpan135) n9659_0_0t6
private theorem n9659_0_0j7 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9659_0_0v (by simp) n9659_0_0t7
private theorem n9659_0_0j8 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9659_0_0v (by simp) n9659_0_0t8
private theorem n9659_0_0j9 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9659_0_0v (by simp) n9659_0_0t9
private theorem n9659_0_0j4 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9659_valid endpointValue9660_valid endpointPass9659_4
private theorem n9659_0_0j10 : SpanFeatureComponent (atomOwner ⟨9659,by decide⟩) 135 (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) (⟨3563749,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9659_valid endpointValue9660_valid endpointPass9659_10
theorem atomReplay9659 : Numerics.SpanFeatureBounds (atomOwner ⟨9659,by decide⟩) (atomSpan ⟨9659,by decide⟩) (atomLeft ⟨9659,by decide⟩) (atomRight ⟨9659,by decide⟩) := by
  have hs : atomSpan ⟨9659,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9659,by decide⟩ = (⟨30790576693,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9659,by decide⟩ = (⟨3563749,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9659_0_0j0
  · exact n9659_0_0j1
  · exact n9659_0_0j2
  · exact n9659_0_0j3
  · exact n9659_0_0j4
  · exact n9659_0_0j5
  · exact n9659_0_0j6
  · exact n9659_0_0j7
  · exact n9659_0_0j8
  · exact n9659_0_0j9
  · exact n9659_0_0j10
private theorem n9660_0_0j0 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9660_0_0v (by simp) n9660_0_0t0
private theorem n9660_0_0j1 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9660_0_0v (by simp) n9660_0_0t1
private theorem n9660_0_0j2 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9660_0_0v (by simp) n9660_0_0t2
private theorem n9660_0_0j3 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9660_0_0v (by simp) n9660_0_0t3
private theorem n9660_0_0j5 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9660_0_0v (by simp) n9660_0_0t5
private theorem n9660_0_0j6 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9660_0_0v (fun _ => activeSpan135) n9660_0_0t6
private theorem n9660_0_0j7 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9660_0_0v (by simp) n9660_0_0t7
private theorem n9660_0_0j8 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9660_0_0v (by simp) n9660_0_0t8
private theorem n9660_0_0j9 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9660_0_0v (by simp) n9660_0_0t9
private theorem n9660_0_0j4 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9660_valid endpointValue9661_valid endpointPass9660_4
private theorem n9660_0_0j10 : SpanFeatureComponent (atomOwner ⟨9660,by decide⟩) 135 (⟨3563749,5242880,by decide,by decide⟩ : ℚ) (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9660_valid endpointValue9661_valid endpointPass9660_10
theorem atomReplay9660 : Numerics.SpanFeatureBounds (atomOwner ⟨9660,by decide⟩) (atomSpan ⟨9660,by decide⟩) (atomLeft ⟨9660,by decide⟩) (atomRight ⟨9660,by decide⟩) := by
  have hs : atomSpan ⟨9660,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9660,by decide⟩ = (⟨3563749,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9660,by decide⟩ = (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9660_0_0j0
  · exact n9660_0_0j1
  · exact n9660_0_0j2
  · exact n9660_0_0j3
  · exact n9660_0_0j4
  · exact n9660_0_0j5
  · exact n9660_0_0j6
  · exact n9660_0_0j7
  · exact n9660_0_0j8
  · exact n9660_0_0j9
  · exact n9660_0_0j10
private theorem n9661_0_0j0 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9661_0_0v (by simp) n9661_0_0t0
private theorem n9661_0_0j1 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9661_0_0v (by simp) n9661_0_0t1
private theorem n9661_0_0j2 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9661_0_0v (by simp) n9661_0_0t2
private theorem n9661_0_0j3 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9661_0_0v (by simp) n9661_0_0t3
private theorem n9661_0_0j5 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9661_0_0v (by simp) n9661_0_0t5
private theorem n9661_0_0j6 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9661_0_0v (fun _ => activeSpan135) n9661_0_0t6
private theorem n9661_0_0j7 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9661_0_0v (by simp) n9661_0_0t7
private theorem n9661_0_0j8 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9661_0_0v (by simp) n9661_0_0t8
private theorem n9661_0_0j9 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9661_0_0v (by simp) n9661_0_0t9
private theorem n9661_0_0j4 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9661_valid endpointValue9662_valid endpointPass9661_4
private theorem n9661_0_0j10 : SpanFeatureComponent (atomOwner ⟨9661,by decide⟩) 135 (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9661_valid endpointValue9662_valid endpointPass9661_10
theorem atomReplay9661 : Numerics.SpanFeatureBounds (atomOwner ⟨9661,by decide⟩) (atomSpan ⟨9661,by decide⟩) (atomLeft ⟨9661,by decide⟩) (atomRight ⟨9661,by decide⟩) := by
  have hs : atomSpan ⟨9661,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9661,by decide⟩ = (⟨30791004371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9661,by decide⟩ = (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9661_0_0j0
  · exact n9661_0_0j1
  · exact n9661_0_0j2
  · exact n9661_0_0j3
  · exact n9661_0_0j4
  · exact n9661_0_0j5
  · exact n9661_0_0j6
  · exact n9661_0_0j7
  · exact n9661_0_0j8
  · exact n9661_0_0j9
  · exact n9661_0_0j10
private theorem n9662_0_0j0 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9662_0_0v (by simp) n9662_0_0t0
private theorem n9662_0_0j1 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9662_0_0v (by simp) n9662_0_0t1
private theorem n9662_0_0j2 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9662_0_0v (by simp) n9662_0_0t2
private theorem n9662_0_0j3 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9662_0_0v (by simp) n9662_0_0t3
private theorem n9662_0_0j5 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9662_0_0v (by simp) n9662_0_0t5
private theorem n9662_0_0j6 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9662_0_0v (fun _ => activeSpan135) n9662_0_0t6
private theorem n9662_0_0j7 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9662_0_0v (by simp) n9662_0_0t7
private theorem n9662_0_0j8 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9662_0_0v (by simp) n9662_0_0t8
private theorem n9662_0_0j9 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9662_0_0v (by simp) n9662_0_0t9
private theorem n9662_0_0j4 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9662_valid endpointValue9663_valid endpointPass9662_4
private theorem n9662_0_0j10 : SpanFeatureComponent (atomOwner ⟨9662,by decide⟩) 135 (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9662_valid endpointValue9663_valid endpointPass9662_10
theorem atomReplay9662 : Numerics.SpanFeatureBounds (atomOwner ⟨9662,by decide⟩) (atomSpan ⟨9662,by decide⟩) (atomLeft ⟨9662,by decide⟩) (atomRight ⟨9662,by decide⟩) := by
  have hs : atomSpan ⟨9662,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9662,by decide⟩ = (⟨769780393,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9662,by decide⟩ = (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9662_0_0j0
  · exact n9662_0_0j1
  · exact n9662_0_0j2
  · exact n9662_0_0j3
  · exact n9662_0_0j4
  · exact n9662_0_0j5
  · exact n9662_0_0j6
  · exact n9662_0_0j7
  · exact n9662_0_0j8
  · exact n9662_0_0j9
  · exact n9662_0_0j10
private theorem n9663_0_0j0 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9663_0_0v (by simp) n9663_0_0t0
private theorem n9663_0_0j1 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9663_0_0v (by simp) n9663_0_0t1
private theorem n9663_0_0j2 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9663_0_0v (by simp) n9663_0_0t2
private theorem n9663_0_0j3 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9663_0_0v (by simp) n9663_0_0t3
private theorem n9663_0_0j5 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9663_0_0v (by simp) n9663_0_0t5
private theorem n9663_0_0j6 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9663_0_0v (fun _ => activeSpan135) n9663_0_0t6
private theorem n9663_0_0j7 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9663_0_0v (by simp) n9663_0_0t7
private theorem n9663_0_0j8 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9663_0_0v (by simp) n9663_0_0t8
private theorem n9663_0_0j9 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9663_0_0v (by simp) n9663_0_0t9
private theorem n9663_0_0j4 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9663_valid endpointValue9664_valid endpointPass9663_4
private theorem n9663_0_0j10 : SpanFeatureComponent (atomOwner ⟨9663,by decide⟩) 135 (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) (⟨60139909,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9663_valid endpointValue9664_valid endpointPass9663_10
theorem atomReplay9663 : Numerics.SpanFeatureBounds (atomOwner ⟨9663,by decide⟩) (atomSpan ⟨9663,by decide⟩) (atomLeft ⟨9663,by decide⟩) (atomRight ⟨9663,by decide⟩) := by
  have hs : atomSpan ⟨9663,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9663,by decide⟩ = (⟨1140423163,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9663,by decide⟩ = (⟨60139909,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9663_0_0j0
  · exact n9663_0_0j1
  · exact n9663_0_0j2
  · exact n9663_0_0j3
  · exact n9663_0_0j4
  · exact n9663_0_0j5
  · exact n9663_0_0j6
  · exact n9663_0_0j7
  · exact n9663_0_0j8
  · exact n9663_0_0j9
  · exact n9663_0_0j10

theorem replayPart301 : CoversIndices AtomReplayed 9632 9664 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9632 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9632
  · intro h
    exact atomReplay9633
  · intro h
    exact atomReplay9634
  · intro h
    exact atomReplay9635
  · intro h
    exact atomReplay9636
  · intro h
    exact atomReplay9637
  · intro h
    exact atomReplay9638
  · intro h
    exact atomReplay9639
  · intro h
    exact atomReplay9640
  · intro h
    exact atomReplay9641
  · intro h
    exact atomReplay9642
  · intro h
    exact atomReplay9643
  · intro h
    exact atomReplay9644
  · intro h
    exact atomReplay9645
  · intro h
    exact atomReplay9646
  · intro h
    exact atomReplay9647
  · intro h
    exact atomReplay9648
  · intro h
    exact atomReplay9649
  · intro h
    exact atomReplay9650
  · intro h
    exact atomReplay9651
  · intro h
    exact atomReplay9652
  · intro h
    exact atomReplay9653
  · intro h
    exact atomReplay9654
  · intro h
    exact atomReplay9655
  · intro h
    exact atomReplay9656
  · intro h
    exact atomReplay9657
  · intro h
    exact atomReplay9658
  · intro h
    exact atomReplay9659
  · intro h
    exact atomReplay9660
  · intro h
    exact atomReplay9661
  · intro h
    exact atomReplay9662
  · intro h
    exact atomReplay9663
end Frankl.CertificateFeature
