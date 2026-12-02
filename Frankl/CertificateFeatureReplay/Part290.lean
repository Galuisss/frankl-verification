import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part290
import Frankl.CertificateFeatureReplay.Part288
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9280_0_0j0 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9280_0_0v (by simp) n9280_0_0t0
private theorem n9280_0_0j1 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9280_0_0v (by simp) n9280_0_0t1
private theorem n9280_0_0j2 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9280_0_0v (by simp) n9280_0_0t2
private theorem n9280_0_0j3 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9280_0_0v (by simp) n9280_0_0t3
private theorem n9280_0_0j5 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9280_0_0v (by simp) n9280_0_0t5
private theorem n9280_0_0j6 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9280_0_0v (fun _ => activeSpan135) n9280_0_0t6
private theorem n9280_0_0j7 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9280_0_0v (by simp) n9280_0_0t7
private theorem n9280_0_0j8 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9280_0_0v (by simp) n9280_0_0t8
private theorem n9280_0_0j9 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9280_0_0v (by simp) n9280_0_0t9
private theorem n9280_0_0j4 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9280_valid endpointValue9281_valid endpointPass9280_4
private theorem n9280_0_0j10 : SpanFeatureComponent (atomOwner ⟨9280,by decide⟩) 135 (⟨11970641,17694720,by decide,by decide⟩ : ℚ) (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9280_valid endpointValue9281_valid endpointPass9280_10
theorem atomReplay9280 : Numerics.SpanFeatureBounds (atomOwner ⟨9280,by decide⟩) (atomSpan ⟨9280,by decide⟩) (atomLeft ⟨9280,by decide⟩) (atomRight ⟨9280,by decide⟩) := by
  have hs : atomSpan ⟨9280,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9280,by decide⟩ = (⟨11970641,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9280,by decide⟩ = (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9280_0_0j0
  · exact n9280_0_0j1
  · exact n9280_0_0j2
  · exact n9280_0_0j3
  · exact n9280_0_0j4
  · exact n9280_0_0j5
  · exact n9280_0_0j6
  · exact n9280_0_0j7
  · exact n9280_0_0j8
  · exact n9280_0_0j9
  · exact n9280_0_0j10
private theorem n9281_0_0j0 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9281_0_0v (by simp) n9281_0_0t0
private theorem n9281_0_0j1 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9281_0_0v (by simp) n9281_0_0t1
private theorem n9281_0_0j2 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9281_0_0v (by simp) n9281_0_0t2
private theorem n9281_0_0j3 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9281_0_0v (by simp) n9281_0_0t3
private theorem n9281_0_0j5 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9281_0_0v (by simp) n9281_0_0t5
private theorem n9281_0_0j6 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9281_0_0v (fun _ => activeSpan135) n9281_0_0t6
private theorem n9281_0_0j7 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9281_0_0v (by simp) n9281_0_0t7
private theorem n9281_0_0j8 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9281_0_0v (by simp) n9281_0_0t8
private theorem n9281_0_0j9 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9281_0_0v (by simp) n9281_0_0t9
private theorem n9281_0_0j4 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9281_valid endpointValue9282_valid endpointPass9281_4
private theorem n9281_0_0j10 : SpanFeatureComponent (atomOwner ⟨9281,by decide⟩) 135 (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) (⟨28375613,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9281_valid endpointValue9282_valid endpointPass9281_10
theorem atomReplay9281 : Numerics.SpanFeatureBounds (atomOwner ⟨9281,by decide⟩) (atomSpan ⟨9281,by decide⟩) (atomLeft ⟨9281,by decide⟩) (atomRight ⟨9281,by decide⟩) := by
  have hs : atomSpan ⟨9281,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9281,by decide⟩ = (⟨30645251191,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9281,by decide⟩ = (⟨28375613,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9281_0_0j0
  · exact n9281_0_0j1
  · exact n9281_0_0j2
  · exact n9281_0_0j3
  · exact n9281_0_0j4
  · exact n9281_0_0j5
  · exact n9281_0_0j6
  · exact n9281_0_0j7
  · exact n9281_0_0j8
  · exact n9281_0_0j9
  · exact n9281_0_0j10
private theorem n9282_0_0j0 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9282_0_0v (by simp) n9282_0_0t0
private theorem n9282_0_0j1 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9282_0_0v (by simp) n9282_0_0t1
private theorem n9282_0_0j2 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9282_0_0v (by simp) n9282_0_0t2
private theorem n9282_0_0j3 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9282_0_0v (by simp) n9282_0_0t3
private theorem n9282_0_0j5 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9282_0_0v (by simp) n9282_0_0t5
private theorem n9282_0_0j6 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9282_0_0v (fun _ => activeSpan135) n9282_0_0t6
private theorem n9282_0_0j7 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9282_0_0v (by simp) n9282_0_0t7
private theorem n9282_0_0j8 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9282_0_0v (by simp) n9282_0_0t8
private theorem n9282_0_0j9 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9282_0_0v (by simp) n9282_0_0t9
private theorem n9282_0_0j4 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9282_valid endpointValue9283_valid endpointPass9282_4
private theorem n9282_0_0j10 : SpanFeatureComponent (atomOwner ⟨9282,by decide⟩) 135 (⟨28375613,41943040,by decide,by decide⟩ : ℚ) (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9282_valid endpointValue9283_valid endpointPass9282_10
theorem atomReplay9282 : Numerics.SpanFeatureBounds (atomOwner ⟨9282,by decide⟩) (atomSpan ⟨9282,by decide⟩) (atomLeft ⟨9282,by decide⟩) (atomRight ⟨9282,by decide⟩) := by
  have hs : atomSpan ⟨9282,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9282,by decide⟩ = (⟨28375613,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9282,by decide⟩ = (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9282_0_0j0
  · exact n9282_0_0j1
  · exact n9282_0_0j2
  · exact n9282_0_0j3
  · exact n9282_0_0j4
  · exact n9282_0_0j5
  · exact n9282_0_0j6
  · exact n9282_0_0j7
  · exact n9282_0_0j8
  · exact n9282_0_0j9
  · exact n9282_0_0j10
private theorem n9283_0_0j0 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9283_0_0v (by simp) n9283_0_0t0
private theorem n9283_0_0j1 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9283_0_0v (by simp) n9283_0_0t1
private theorem n9283_0_0j2 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9283_0_0v (by simp) n9283_0_0t2
private theorem n9283_0_0j3 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9283_0_0v (by simp) n9283_0_0t3
private theorem n9283_0_0j5 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9283_0_0v (by simp) n9283_0_0t5
private theorem n9283_0_0j6 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9283_0_0v (fun _ => activeSpan135) n9283_0_0t6
private theorem n9283_0_0j7 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9283_0_0v (by simp) n9283_0_0t7
private theorem n9283_0_0j8 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9283_0_0v (by simp) n9283_0_0t8
private theorem n9283_0_0j9 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9283_0_0v (by simp) n9283_0_0t9
private theorem n9283_0_0j4 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9283_valid endpointValue9284_valid endpointPass9283_4
private theorem n9283_0_0j10 : SpanFeatureComponent (atomOwner ⟨9283,by decide⟩) 135 (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) (⟨478851337,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9283_valid endpointValue9284_valid endpointPass9283_10
theorem atomReplay9283 : Numerics.SpanFeatureBounds (atomOwner ⟨9283,by decide⟩) (atomSpan ⟨9283,by decide⟩) (atomLeft ⟨9283,by decide⟩) (atomRight ⟨9283,by decide⟩) := by
  have hs : atomSpan ⟨9283,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9283,by decide⟩ = (⟨30646073501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9283,by decide⟩ = (⟨478851337,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9283_0_0j0
  · exact n9283_0_0j1
  · exact n9283_0_0j2
  · exact n9283_0_0j3
  · exact n9283_0_0j4
  · exact n9283_0_0j5
  · exact n9283_0_0j6
  · exact n9283_0_0j7
  · exact n9283_0_0j8
  · exact n9283_0_0j9
  · exact n9283_0_0j10
private theorem n9284_0_0j0 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9284_0_0v (by simp) n9284_0_0t0
private theorem n9284_0_0j1 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9284_0_0v (by simp) n9284_0_0t1
private theorem n9284_0_0j2 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9284_0_0v (by simp) n9284_0_0t2
private theorem n9284_0_0j3 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9284_0_0v (by simp) n9284_0_0t3
private theorem n9284_0_0j5 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9284_0_0v (by simp) n9284_0_0t5
private theorem n9284_0_0j6 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9284_0_0v (fun _ => activeSpan135) n9284_0_0t6
private theorem n9284_0_0j7 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9284_0_0v (by simp) n9284_0_0t7
private theorem n9284_0_0j8 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9284_0_0v (by simp) n9284_0_0t8
private theorem n9284_0_0j9 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9284_0_0v (by simp) n9284_0_0t9
private theorem n9284_0_0j4 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9284_valid endpointValue9285_valid endpointPass9284_4
private theorem n9284_0_0j10 : SpanFeatureComponent (atomOwner ⟨9284,by decide⟩) 135 (⟨478851337,707788800,by decide,by decide⟩ : ℚ) (⟨227014061,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9284_valid endpointValue9285_valid endpointPass9284_10
theorem atomReplay9284 : Numerics.SpanFeatureBounds (atomOwner ⟨9284,by decide⟩) (atomSpan ⟨9284,by decide⟩) (atomLeft ⟨9284,by decide⟩) (atomRight ⟨9284,by decide⟩) := by
  have hs : atomSpan ⟨9284,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9284,by decide⟩ = (⟨478851337,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9284,by decide⟩ = (⟨227014061,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9284_0_0j0
  · exact n9284_0_0j1
  · exact n9284_0_0j2
  · exact n9284_0_0j3
  · exact n9284_0_0j4
  · exact n9284_0_0j5
  · exact n9284_0_0j6
  · exact n9284_0_0j7
  · exact n9284_0_0j8
  · exact n9284_0_0j9
  · exact n9284_0_0j10
private theorem n9285_0_0j0 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9285_0_0v (by simp) n9285_0_0t0
private theorem n9285_0_0j1 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9285_0_0v (by simp) n9285_0_0t1
private theorem n9285_0_0j2 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9285_0_0v (by simp) n9285_0_0t2
private theorem n9285_0_0j3 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9285_0_0v (by simp) n9285_0_0t3
private theorem n9285_0_0j5 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9285_0_0v (by simp) n9285_0_0t5
private theorem n9285_0_0j6 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9285_0_0v (fun _ => activeSpan135) n9285_0_0t6
private theorem n9285_0_0j7 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9285_0_0v (by simp) n9285_0_0t7
private theorem n9285_0_0j8 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9285_0_0v (by simp) n9285_0_0t8
private theorem n9285_0_0j9 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9285_0_0v (by simp) n9285_0_0t9
private theorem n9285_0_0j4 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9285_valid endpointValue9286_valid endpointPass9285_4
private theorem n9285_0_0j10 : SpanFeatureComponent (atomOwner ⟨9285,by decide⟩) 135 (⟨227014061,335544320,by decide,by decide⟩ : ℚ) (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9285_valid endpointValue9286_valid endpointPass9285_10
theorem atomReplay9285 : Numerics.SpanFeatureBounds (atomOwner ⟨9285,by decide⟩) (atomSpan ⟨9285,by decide⟩) (atomLeft ⟨9285,by decide⟩) (atomRight ⟨9285,by decide⟩) := by
  have hs : atomSpan ⟨9285,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9285,by decide⟩ = (⟨227014061,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9285,by decide⟩ = (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9285_0_0j0
  · exact n9285_0_0j1
  · exact n9285_0_0j2
  · exact n9285_0_0j3
  · exact n9285_0_0j4
  · exact n9285_0_0j5
  · exact n9285_0_0j6
  · exact n9285_0_0j7
  · exact n9285_0_0j8
  · exact n9285_0_0j9
  · exact n9285_0_0j10
private theorem n9286_0_0j0 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9286_0_0v (by simp) n9286_0_0t0
private theorem n9286_0_0j1 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9286_0_0v (by simp) n9286_0_0t1
private theorem n9286_0_0j2 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9286_0_0v (by simp) n9286_0_0t2
private theorem n9286_0_0j3 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9286_0_0v (by simp) n9286_0_0t3
private theorem n9286_0_0j5 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9286_0_0v (by simp) n9286_0_0t5
private theorem n9286_0_0j6 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9286_0_0v (fun _ => activeSpan135) n9286_0_0t6
private theorem n9286_0_0j7 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9286_0_0v (by simp) n9286_0_0t7
private theorem n9286_0_0j8 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9286_0_0v (by simp) n9286_0_0t8
private theorem n9286_0_0j9 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9286_0_0v (by simp) n9286_0_0t9
private theorem n9286_0_0j4 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9286_valid endpointValue9287_valid endpointPass9286_4
private theorem n9286_0_0j10 : SpanFeatureComponent (atomOwner ⟨9286,by decide⟩) 135 (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9286_valid endpointValue9287_valid endpointPass9286_10
theorem atomReplay9286 : Numerics.SpanFeatureBounds (atomOwner ⟨9286,by decide⟩) (atomSpan ⟨9286,by decide⟩) (atomLeft ⟨9286,by decide⟩) (atomRight ⟨9286,by decide⟩) := by
  have hs : atomSpan ⟨9286,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9286,by decide⟩ = (⟨3830913937,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9286,by decide⟩ = (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9286_0_0j0
  · exact n9286_0_0j1
  · exact n9286_0_0j2
  · exact n9286_0_0j3
  · exact n9286_0_0j4
  · exact n9286_0_0j5
  · exact n9286_0_0j6
  · exact n9286_0_0j7
  · exact n9286_0_0j8
  · exact n9286_0_0j9
  · exact n9286_0_0j10
private theorem n9287_0_0j0 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9287_0_0v (by simp) n9287_0_0t0
private theorem n9287_0_0j1 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9287_0_0v (by simp) n9287_0_0t1
private theorem n9287_0_0j2 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9287_0_0v (by simp) n9287_0_0t2
private theorem n9287_0_0j3 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9287_0_0v (by simp) n9287_0_0t3
private theorem n9287_0_0j5 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9287_0_0v (by simp) n9287_0_0t5
private theorem n9287_0_0j6 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9287_0_0v (fun _ => activeSpan135) n9287_0_0t6
private theorem n9287_0_0j7 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9287_0_0v (by simp) n9287_0_0t7
private theorem n9287_0_0j8 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9287_0_0v (by simp) n9287_0_0t8
private theorem n9287_0_0j9 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9287_0_0v (by simp) n9287_0_0t9
private theorem n9287_0_0j4 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9287_valid endpointValue9288_valid endpointPass9287_4
private theorem n9287_0_0j10 : SpanFeatureComponent (atomOwner ⟨9287,by decide⟩) 135 (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) (⟨34641,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9287_valid endpointValue9288_valid endpointPass9287_10
theorem atomReplay9287 : Numerics.SpanFeatureBounds (atomOwner ⟨9287,by decide⟩) (atomSpan ⟨9287,by decide⟩) (atomLeft ⟨9287,by decide⟩) (atomRight ⟨9287,by decide⟩) := by
  have hs : atomSpan ⟨9287,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9287,by decide⟩ = (⟨6129545069,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9287,by decide⟩ = (⟨34641,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9287_0_0j0
  · exact n9287_0_0j1
  · exact n9287_0_0j2
  · exact n9287_0_0j3
  · exact n9287_0_0j4
  · exact n9287_0_0j5
  · exact n9287_0_0j6
  · exact n9287_0_0j7
  · exact n9287_0_0j8
  · exact n9287_0_0j9
  · exact n9287_0_0j10
private theorem n9288_0_0j0 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9288_0_0v (by simp) n9288_0_0t0
private theorem n9288_0_0j1 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9288_0_0v (by simp) n9288_0_0t1
private theorem n9288_0_0j2 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9288_0_0v (by simp) n9288_0_0t2
private theorem n9288_0_0j3 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9288_0_0v (by simp) n9288_0_0t3
private theorem n9288_0_0j5 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9288_0_0v (by simp) n9288_0_0t5
private theorem n9288_0_0j6 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9288_0_0v (fun _ => activeSpan135) n9288_0_0t6
private theorem n9288_0_0j7 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9288_0_0v (by simp) n9288_0_0t7
private theorem n9288_0_0j8 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9288_0_0v (by simp) n9288_0_0t8
private theorem n9288_0_0j9 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9288_0_0v (by simp) n9288_0_0t9
private theorem n9288_0_0j4 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9288_valid endpointValue9289_valid endpointPass9288_4
private theorem n9288_0_0j10 : SpanFeatureComponent (atomOwner ⟨9288,by decide⟩) 135 (⟨34641,51200,by decide,by decide⟩ : ℚ) (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9288_valid endpointValue9289_valid endpointPass9288_10
theorem atomReplay9288 : Numerics.SpanFeatureBounds (atomOwner ⟨9288,by decide⟩) (atomSpan ⟨9288,by decide⟩) (atomLeft ⟨9288,by decide⟩) (atomRight ⟨9288,by decide⟩) := by
  have hs : atomSpan ⟨9288,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9288,by decide⟩ = (⟨34641,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9288,by decide⟩ = (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9288_0_0j0
  · exact n9288_0_0j1
  · exact n9288_0_0j2
  · exact n9288_0_0j3
  · exact n9288_0_0j4
  · exact n9288_0_0j5
  · exact n9288_0_0j6
  · exact n9288_0_0j7
  · exact n9288_0_0j8
  · exact n9288_0_0j9
  · exact n9288_0_0j10
private theorem n9289_0_0j0 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9289_0_0v (by simp) n9289_0_0t0
private theorem n9289_0_0j1 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9289_0_0v (by simp) n9289_0_0t1
private theorem n9289_0_0j2 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9289_0_0v (by simp) n9289_0_0t2
private theorem n9289_0_0j3 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9289_0_0v (by simp) n9289_0_0t3
private theorem n9289_0_0j5 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9289_0_0v (by simp) n9289_0_0t5
private theorem n9289_0_0j6 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9289_0_0v (fun _ => activeSpan135) n9289_0_0t6
private theorem n9289_0_0j7 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9289_0_0v (by simp) n9289_0_0t7
private theorem n9289_0_0j8 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9289_0_0v (by simp) n9289_0_0t8
private theorem n9289_0_0j9 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9289_0_0v (by simp) n9289_0_0t9
private theorem n9289_0_0j4 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9289_valid endpointValue9290_valid endpointPass9289_4
private theorem n9289_0_0j10 : SpanFeatureComponent (atomOwner ⟨9289,by decide⟩) 135 (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9289_valid endpointValue9290_valid endpointPass9289_10
theorem atomReplay9289 : Numerics.SpanFeatureBounds (atomOwner ⟨9289,by decide⟩) (atomSpan ⟨9289,by decide⟩) (atomLeft ⟨9289,by decide⟩) (atomRight ⟨9289,by decide⟩) := by
  have hs : atomSpan ⟨9289,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9289,by decide⟩ = (⟨30648554783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9289,by decide⟩ = (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9289_0_0j0
  · exact n9289_0_0j1
  · exact n9289_0_0j2
  · exact n9289_0_0j3
  · exact n9289_0_0j4
  · exact n9289_0_0j5
  · exact n9289_0_0j6
  · exact n9289_0_0j7
  · exact n9289_0_0j8
  · exact n9289_0_0j9
  · exact n9289_0_0j10
private theorem n9290_0_0j0 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9290_0_0v (by simp) n9290_0_0t0
private theorem n9290_0_0j1 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9290_0_0v (by simp) n9290_0_0t1
private theorem n9290_0_0j2 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9290_0_0v (by simp) n9290_0_0t2
private theorem n9290_0_0j3 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9290_0_0v (by simp) n9290_0_0t3
private theorem n9290_0_0j5 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9290_0_0v (by simp) n9290_0_0t5
private theorem n9290_0_0j6 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9290_0_0v (fun _ => activeSpan135) n9290_0_0t6
private theorem n9290_0_0j7 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9290_0_0v (by simp) n9290_0_0t7
private theorem n9290_0_0j8 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9290_0_0v (by simp) n9290_0_0t8
private theorem n9290_0_0j9 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9290_0_0v (by simp) n9290_0_0t9
private theorem n9290_0_0j4 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9290_valid endpointValue9291_valid endpointPass9290_4
private theorem n9290_0_0j10 : SpanFeatureComponent (atomOwner ⟨9290,by decide⟩) 135 (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9290_valid endpointValue9291_valid endpointPass9290_10
theorem atomReplay9290 : Numerics.SpanFeatureBounds (atomOwner ⟨9290,by decide⟩) (atomSpan ⟨9290,by decide⟩) (atomLeft ⟨9290,by decide⟩) (atomRight ⟨9290,by decide⟩) := by
  have hs : atomSpan ⟨9290,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9290,by decide⟩ = (⟨766224259,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9290,by decide⟩ = (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9290_0_0j0
  · exact n9290_0_0j1
  · exact n9290_0_0j2
  · exact n9290_0_0j3
  · exact n9290_0_0j4
  · exact n9290_0_0j5
  · exact n9290_0_0j6
  · exact n9290_0_0j7
  · exact n9290_0_0j8
  · exact n9290_0_0j9
  · exact n9290_0_0j10
private theorem n9291_0_0j0 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9291_0_0v (by simp) n9291_0_0t0
private theorem n9291_0_0j1 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9291_0_0v (by simp) n9291_0_0t1
private theorem n9291_0_0j2 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9291_0_0v (by simp) n9291_0_0t2
private theorem n9291_0_0j3 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9291_0_0v (by simp) n9291_0_0t3
private theorem n9291_0_0j5 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9291_0_0v (by simp) n9291_0_0t5
private theorem n9291_0_0j6 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9291_0_0v (fun _ => activeSpan135) n9291_0_0t6
private theorem n9291_0_0j7 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9291_0_0v (by simp) n9291_0_0t7
private theorem n9291_0_0j8 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9291_0_0v (by simp) n9291_0_0t8
private theorem n9291_0_0j9 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9291_0_0v (by simp) n9291_0_0t9
private theorem n9291_0_0j4 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9291_valid endpointValue9292_valid endpointPass9291_4
private theorem n9291_0_0j10 : SpanFeatureComponent (atomOwner ⟨9291,by decide⟩) 135 (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) (⟨19156127,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9291_valid endpointValue9292_valid endpointPass9291_10
theorem atomReplay9291 : Numerics.SpanFeatureBounds (atomOwner ⟨9291,by decide⟩) (atomSpan ⟨9291,by decide⟩) (atomLeft ⟨9291,by decide⟩) (atomRight ⟨9291,by decide⟩) := by
  have hs : atomSpan ⟨9291,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9291,by decide⟩ = (⟨1135162463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9291,by decide⟩ = (⟨19156127,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9291_0_0j0
  · exact n9291_0_0j1
  · exact n9291_0_0j2
  · exact n9291_0_0j3
  · exact n9291_0_0j4
  · exact n9291_0_0j5
  · exact n9291_0_0j6
  · exact n9291_0_0j7
  · exact n9291_0_0j8
  · exact n9291_0_0j9
  · exact n9291_0_0j10
private theorem n9292_0_0j0 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9292_0_0v (by simp) n9292_0_0t0
private theorem n9292_0_0j1 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9292_0_0v (by simp) n9292_0_0t1
private theorem n9292_0_0j2 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9292_0_0v (by simp) n9292_0_0t2
private theorem n9292_0_0j3 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9292_0_0v (by simp) n9292_0_0t3
private theorem n9292_0_0j5 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9292_0_0v (by simp) n9292_0_0t5
private theorem n9292_0_0j6 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9292_0_0v (fun _ => activeSpan135) n9292_0_0t6
private theorem n9292_0_0j7 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9292_0_0v (by simp) n9292_0_0t7
private theorem n9292_0_0j8 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9292_0_0v (by simp) n9292_0_0t8
private theorem n9292_0_0j9 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9292_0_0v (by simp) n9292_0_0t9
private theorem n9292_0_0j4 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9292_valid endpointValue9293_valid endpointPass9292_4
private theorem n9292_0_0j10 : SpanFeatureComponent (atomOwner ⟨9292,by decide⟩) 135 (⟨19156127,28311552,by decide,by decide⟩ : ℚ) (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9292_valid endpointValue9293_valid endpointPass9292_10
theorem atomReplay9292 : Numerics.SpanFeatureBounds (atomOwner ⟨9292,by decide⟩) (atomSpan ⟨9292,by decide⟩) (atomLeft ⟨9292,by decide⟩) (atomRight ⟨9292,by decide⟩) := by
  have hs : atomSpan ⟨9292,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9292,by decide⟩ = (⟨19156127,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9292,by decide⟩ = (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9292_0_0j0
  · exact n9292_0_0j1
  · exact n9292_0_0j2
  · exact n9292_0_0j3
  · exact n9292_0_0j4
  · exact n9292_0_0j5
  · exact n9292_0_0j6
  · exact n9292_0_0j7
  · exact n9292_0_0j8
  · exact n9292_0_0j9
  · exact n9292_0_0j10
private theorem n9293_0_0j0 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9293_0_0v (by simp) n9293_0_0t0
private theorem n9293_0_0j1 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9293_0_0v (by simp) n9293_0_0t1
private theorem n9293_0_0j2 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9293_0_0v (by simp) n9293_0_0t2
private theorem n9293_0_0j3 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9293_0_0v (by simp) n9293_0_0t3
private theorem n9293_0_0j5 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9293_0_0v (by simp) n9293_0_0t5
private theorem n9293_0_0j6 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9293_0_0v (fun _ => activeSpan135) n9293_0_0t6
private theorem n9293_0_0j7 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9293_0_0v (by simp) n9293_0_0t7
private theorem n9293_0_0j8 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9293_0_0v (by simp) n9293_0_0t8
private theorem n9293_0_0j9 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9293_0_0v (by simp) n9293_0_0t9
private theorem n9293_0_0j4 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9293_valid endpointValue9294_valid endpointPass9293_4
private theorem n9293_0_0j10 : SpanFeatureComponent (atomOwner ⟨9293,by decide⟩) 135 (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) (⟨141901103,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9293_valid endpointValue9294_valid endpointPass9293_10
theorem atomReplay9293 : Numerics.SpanFeatureBounds (atomOwner ⟨9293,by decide⟩) (atomSpan ⟨9293,by decide⟩) (atomLeft ⟨9293,by decide⟩) (atomRight ⟨9293,by decide⟩) := by
  have hs : atomSpan ⟨9293,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9293,by decide⟩ = (⟨30650220451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9293,by decide⟩ = (⟨141901103,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9293_0_0j0
  · exact n9293_0_0j1
  · exact n9293_0_0j2
  · exact n9293_0_0j3
  · exact n9293_0_0j4
  · exact n9293_0_0j5
  · exact n9293_0_0j6
  · exact n9293_0_0j7
  · exact n9293_0_0j8
  · exact n9293_0_0j9
  · exact n9293_0_0j10
private theorem n9294_0_0j0 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9294_0_0v (by simp) n9294_0_0t0
private theorem n9294_0_0j1 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9294_0_0v (by simp) n9294_0_0t1
private theorem n9294_0_0j2 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9294_0_0v (by simp) n9294_0_0t2
private theorem n9294_0_0j3 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9294_0_0v (by simp) n9294_0_0t3
private theorem n9294_0_0j5 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9294_0_0v (by simp) n9294_0_0t5
private theorem n9294_0_0j6 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9294_0_0v (fun _ => activeSpan135) n9294_0_0t6
private theorem n9294_0_0j7 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9294_0_0v (by simp) n9294_0_0t7
private theorem n9294_0_0j8 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9294_0_0v (by simp) n9294_0_0t8
private theorem n9294_0_0j9 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9294_0_0v (by simp) n9294_0_0t9
private theorem n9294_0_0j4 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9294_valid endpointValue9295_valid endpointPass9294_4
private theorem n9294_0_0j10 : SpanFeatureComponent (atomOwner ⟨9294,by decide⟩) 135 (⟨141901103,209715200,by decide,by decide⟩ : ℚ) (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9294_valid endpointValue9295_valid endpointPass9294_10
theorem atomReplay9294 : Numerics.SpanFeatureBounds (atomOwner ⟨9294,by decide⟩) (atomSpan ⟨9294,by decide⟩) (atomLeft ⟨9294,by decide⟩) (atomRight ⟨9294,by decide⟩) := by
  have hs : atomSpan ⟨9294,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9294,by decide⟩ = (⟨141901103,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9294,by decide⟩ = (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9294_0_0j0
  · exact n9294_0_0j1
  · exact n9294_0_0j2
  · exact n9294_0_0j3
  · exact n9294_0_0j4
  · exact n9294_0_0j5
  · exact n9294_0_0j6
  · exact n9294_0_0j7
  · exact n9294_0_0j8
  · exact n9294_0_0j9
  · exact n9294_0_0j10
private theorem n9295_0_0j0 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9295_0_0v (by simp) n9295_0_0t0
private theorem n9295_0_0j1 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9295_0_0v (by simp) n9295_0_0t1
private theorem n9295_0_0j2 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9295_0_0v (by simp) n9295_0_0t2
private theorem n9295_0_0j3 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9295_0_0v (by simp) n9295_0_0t3
private theorem n9295_0_0j5 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9295_0_0v (by simp) n9295_0_0t5
private theorem n9295_0_0j6 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9295_0_0v (fun _ => activeSpan135) n9295_0_0t6
private theorem n9295_0_0j7 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9295_0_0v (by simp) n9295_0_0t7
private theorem n9295_0_0j8 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9295_0_0v (by simp) n9295_0_0t8
private theorem n9295_0_0j9 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9295_0_0v (by simp) n9295_0_0t9
private theorem n9295_0_0j4 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9295_valid endpointValue9296_valid endpointPass9295_4
private theorem n9295_0_0j10 : SpanFeatureComponent (atomOwner ⟨9295,by decide⟩) 135 (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) (⟨59866163,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9295_valid endpointValue9296_valid endpointPass9295_10
theorem atomReplay9295 : Numerics.SpanFeatureBounds (atomOwner ⟨9295,by decide⟩) (atomSpan ⟨9295,by decide⟩) (atomLeft ⟨9295,by decide⟩) (atomRight ⟨9295,by decide⟩) := by
  have hs : atomSpan ⟨9295,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9295,by decide⟩ = (⟨6130211317,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9295,by decide⟩ = (⟨59866163,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9295_0_0j0
  · exact n9295_0_0j1
  · exact n9295_0_0j2
  · exact n9295_0_0j3
  · exact n9295_0_0j4
  · exact n9295_0_0j5
  · exact n9295_0_0j6
  · exact n9295_0_0j7
  · exact n9295_0_0j8
  · exact n9295_0_0j9
  · exact n9295_0_0j10
private theorem n9296_0_0j0 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9296_0_0v (by simp) n9296_0_0t0
private theorem n9296_0_0j1 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9296_0_0v (by simp) n9296_0_0t1
private theorem n9296_0_0j2 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9296_0_0v (by simp) n9296_0_0t2
private theorem n9296_0_0j3 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9296_0_0v (by simp) n9296_0_0t3
private theorem n9296_0_0j5 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9296_0_0v (by simp) n9296_0_0t5
private theorem n9296_0_0j6 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9296_0_0v (fun _ => activeSpan135) n9296_0_0t6
private theorem n9296_0_0j7 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9296_0_0v (by simp) n9296_0_0t7
private theorem n9296_0_0j8 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9296_0_0v (by simp) n9296_0_0t8
private theorem n9296_0_0j9 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9296_0_0v (by simp) n9296_0_0t9
private theorem n9296_0_0j4 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9296_valid endpointValue9297_valid endpointPass9296_4
private theorem n9296_0_0j10 : SpanFeatureComponent (atomOwner ⟨9296,by decide⟩) 135 (⟨59866163,88473600,by decide,by decide⟩ : ℚ) (⟨227051073,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9296_valid endpointValue9297_valid endpointPass9296_10
theorem atomReplay9296 : Numerics.SpanFeatureBounds (atomOwner ⟨9296,by decide⟩) (atomSpan ⟨9296,by decide⟩) (atomLeft ⟨9296,by decide⟩) (atomRight ⟨9296,by decide⟩) := by
  have hs : atomSpan ⟨9296,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9296,by decide⟩ = (⟨59866163,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9296,by decide⟩ = (⟨227051073,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9296_0_0j0
  · exact n9296_0_0j1
  · exact n9296_0_0j2
  · exact n9296_0_0j3
  · exact n9296_0_0j4
  · exact n9296_0_0j5
  · exact n9296_0_0j6
  · exact n9296_0_0j7
  · exact n9296_0_0j8
  · exact n9296_0_0j9
  · exact n9296_0_0j10
private theorem n9297_0_0j0 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9297_0_0v (by simp) n9297_0_0t0
private theorem n9297_0_0j1 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9297_0_0v (by simp) n9297_0_0t1
private theorem n9297_0_0j2 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9297_0_0v (by simp) n9297_0_0t2
private theorem n9297_0_0j3 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9297_0_0v (by simp) n9297_0_0t3
private theorem n9297_0_0j5 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9297_0_0v (by simp) n9297_0_0t5
private theorem n9297_0_0j6 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9297_0_0v (fun _ => activeSpan135) n9297_0_0t6
private theorem n9297_0_0j7 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9297_0_0v (by simp) n9297_0_0t7
private theorem n9297_0_0j8 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9297_0_0v (by simp) n9297_0_0t8
private theorem n9297_0_0j9 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9297_0_0v (by simp) n9297_0_0t9
private theorem n9297_0_0j4 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9297_valid endpointValue9298_valid endpointPass9297_4
private theorem n9297_0_0j10 : SpanFeatureComponent (atomOwner ⟨9297,by decide⟩) 135 (⟨227051073,335544320,by decide,by decide⟩ : ℚ) (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9297_valid endpointValue9298_valid endpointPass9297_10
theorem atomReplay9297 : Numerics.SpanFeatureBounds (atomOwner ⟨9297,by decide⟩) (atomSpan ⟨9297,by decide⟩) (atomLeft ⟨9297,by decide⟩) (atomRight ⟨9297,by decide⟩) := by
  have hs : atomSpan ⟨9297,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9297,by decide⟩ = (⟨227051073,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9297,by decide⟩ = (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9297_0_0j0
  · exact n9297_0_0j1
  · exact n9297_0_0j2
  · exact n9297_0_0j3
  · exact n9297_0_0j4
  · exact n9297_0_0j5
  · exact n9297_0_0j6
  · exact n9297_0_0j7
  · exact n9297_0_0j8
  · exact n9297_0_0j9
  · exact n9297_0_0j10
private theorem n9298_0_0j0 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9298_0_0v (by simp) n9298_0_0t0
private theorem n9298_0_0j1 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9298_0_0v (by simp) n9298_0_0t1
private theorem n9298_0_0j2 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9298_0_0v (by simp) n9298_0_0t2
private theorem n9298_0_0j3 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9298_0_0v (by simp) n9298_0_0t3
private theorem n9298_0_0j5 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9298_0_0v (by simp) n9298_0_0t5
private theorem n9298_0_0j6 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9298_0_0v (fun _ => activeSpan135) n9298_0_0t6
private theorem n9298_0_0j7 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9298_0_0v (by simp) n9298_0_0t7
private theorem n9298_0_0j8 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9298_0_0v (by simp) n9298_0_0t8
private theorem n9298_0_0j9 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9298_0_0v (by simp) n9298_0_0t9
private theorem n9298_0_0j4 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9298_valid endpointValue9299_valid endpointPass9298_4
private theorem n9298_0_0j10 : SpanFeatureComponent (atomOwner ⟨9298,by decide⟩) 135 (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9298_valid endpointValue9299_valid endpointPass9298_10
theorem atomReplay9298 : Numerics.SpanFeatureBounds (atomOwner ⟨9298,by decide⟩) (atomSpan ⟨9298,by decide⟩) (atomLeft ⟨9298,by decide⟩) (atomRight ⟨9298,by decide⟩) := by
  have hs : atomSpan ⟨9298,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9298,by decide⟩ = (⟨3831539347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9298,by decide⟩ = (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9298_0_0j0
  · exact n9298_0_0j1
  · exact n9298_0_0j2
  · exact n9298_0_0j3
  · exact n9298_0_0j4
  · exact n9298_0_0j5
  · exact n9298_0_0j6
  · exact n9298_0_0j7
  · exact n9298_0_0j8
  · exact n9298_0_0j9
  · exact n9298_0_0j10
private theorem n9299_0_0j0 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9299_0_0v (by simp) n9299_0_0t0
private theorem n9299_0_0j1 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9299_0_0v (by simp) n9299_0_0t1
private theorem n9299_0_0j2 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9299_0_0v (by simp) n9299_0_0t2
private theorem n9299_0_0j3 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9299_0_0v (by simp) n9299_0_0t3
private theorem n9299_0_0j5 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9299_0_0v (by simp) n9299_0_0t5
private theorem n9299_0_0j6 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9299_0_0v (fun _ => activeSpan135) n9299_0_0t6
private theorem n9299_0_0j7 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9299_0_0v (by simp) n9299_0_0t7
private theorem n9299_0_0j8 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9299_0_0v (by simp) n9299_0_0t8
private theorem n9299_0_0j9 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9299_0_0v (by simp) n9299_0_0t9
private theorem n9299_0_0j4 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9299_valid endpointValue9300_valid endpointPass9299_4
private theorem n9299_0_0j10 : SpanFeatureComponent (atomOwner ⟨9299,by decide⟩) 135 (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) (⟨3547819,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9299_valid endpointValue9300_valid endpointPass9299_10
theorem atomReplay9299 : Numerics.SpanFeatureBounds (atomOwner ⟨9299,by decide⟩) (atomSpan ⟨9299,by decide⟩) (atomLeft ⟨9299,by decide⟩) (atomRight ⟨9299,by decide⟩) := by
  have hs : atomSpan ⟨9299,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9299,by decide⟩ = (⟨30652735213,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9299,by decide⟩ = (⟨3547819,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9299_0_0j0
  · exact n9299_0_0j1
  · exact n9299_0_0j2
  · exact n9299_0_0j3
  · exact n9299_0_0j4
  · exact n9299_0_0j5
  · exact n9299_0_0j6
  · exact n9299_0_0j7
  · exact n9299_0_0j8
  · exact n9299_0_0j9
  · exact n9299_0_0j10
private theorem n9300_0_0j0 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9300_0_0v (by simp) n9300_0_0t0
private theorem n9300_0_0j1 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9300_0_0v (by simp) n9300_0_0t1
private theorem n9300_0_0j2 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9300_0_0v (by simp) n9300_0_0t2
private theorem n9300_0_0j3 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9300_0_0v (by simp) n9300_0_0t3
private theorem n9300_0_0j5 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9300_0_0v (by simp) n9300_0_0t5
private theorem n9300_0_0j6 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9300_0_0v (fun _ => activeSpan135) n9300_0_0t6
private theorem n9300_0_0j7 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9300_0_0v (by simp) n9300_0_0t7
private theorem n9300_0_0j8 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9300_0_0v (by simp) n9300_0_0t8
private theorem n9300_0_0j9 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9300_0_0v (by simp) n9300_0_0t9
private theorem n9300_0_0j4 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9300_valid endpointValue9301_valid endpointPass9300_4
private theorem n9300_0_0j10 : SpanFeatureComponent (atomOwner ⟨9300,by decide⟩) 135 (⟨3547819,5242880,by decide,by decide⟩ : ℚ) (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9300_valid endpointValue9301_valid endpointPass9300_10
theorem atomReplay9300 : Numerics.SpanFeatureBounds (atomOwner ⟨9300,by decide⟩) (atomSpan ⟨9300,by decide⟩) (atomLeft ⟨9300,by decide⟩) (atomRight ⟨9300,by decide⟩) := by
  have hs : atomSpan ⟨9300,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9300,by decide⟩ = (⟨3547819,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9300,by decide⟩ = (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9300_0_0j0
  · exact n9300_0_0j1
  · exact n9300_0_0j2
  · exact n9300_0_0j3
  · exact n9300_0_0j4
  · exact n9300_0_0j5
  · exact n9300_0_0j6
  · exact n9300_0_0j7
  · exact n9300_0_0j8
  · exact n9300_0_0j9
  · exact n9300_0_0j10
private theorem n9301_0_0j0 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9301_0_0v (by simp) n9301_0_0t0
private theorem n9301_0_0j1 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9301_0_0v (by simp) n9301_0_0t1
private theorem n9301_0_0j2 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9301_0_0v (by simp) n9301_0_0t2
private theorem n9301_0_0j3 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9301_0_0v (by simp) n9301_0_0t3
private theorem n9301_0_0j5 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9301_0_0v (by simp) n9301_0_0t5
private theorem n9301_0_0j6 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9301_0_0v (fun _ => activeSpan135) n9301_0_0t6
private theorem n9301_0_0j7 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9301_0_0v (by simp) n9301_0_0t7
private theorem n9301_0_0j8 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9301_0_0v (by simp) n9301_0_0t8
private theorem n9301_0_0j9 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9301_0_0v (by simp) n9301_0_0t9
private theorem n9301_0_0j4 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9301_valid endpointValue9302_valid endpointPass9301_4
private theorem n9301_0_0j10 : SpanFeatureComponent (atomOwner ⟨9301,by decide⟩) 135 (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9301_valid endpointValue9302_valid endpointPass9301_10
theorem atomReplay9301 : Numerics.SpanFeatureBounds (atomOwner ⟨9301,by decide⟩) (atomSpan ⟨9301,by decide⟩) (atomLeft ⟨9301,by decide⟩) (atomRight ⟨9301,by decide⟩) := by
  have hs : atomSpan ⟨9301,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9301,by decide⟩ = (⟨30653577611,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9301,by decide⟩ = (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9301_0_0j0
  · exact n9301_0_0j1
  · exact n9301_0_0j2
  · exact n9301_0_0j3
  · exact n9301_0_0j4
  · exact n9301_0_0j5
  · exact n9301_0_0j6
  · exact n9301_0_0j7
  · exact n9301_0_0j8
  · exact n9301_0_0j9
  · exact n9301_0_0j10
private theorem n9302_0_0j0 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9302_0_0v (by simp) n9302_0_0t0
private theorem n9302_0_0j1 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9302_0_0v (by simp) n9302_0_0t1
private theorem n9302_0_0j2 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9302_0_0v (by simp) n9302_0_0t2
private theorem n9302_0_0j3 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9302_0_0v (by simp) n9302_0_0t3
private theorem n9302_0_0j5 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9302_0_0v (by simp) n9302_0_0t5
private theorem n9302_0_0j6 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9302_0_0v (fun _ => activeSpan135) n9302_0_0t6
private theorem n9302_0_0j7 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9302_0_0v (by simp) n9302_0_0t7
private theorem n9302_0_0j8 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9302_0_0v (by simp) n9302_0_0t8
private theorem n9302_0_0j9 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9302_0_0v (by simp) n9302_0_0t9
private theorem n9302_0_0j4 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9302_valid endpointValue9303_valid endpointPass9302_4
private theorem n9302_0_0j10 : SpanFeatureComponent (atomOwner ⟨9302,by decide⟩) 135 (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9302_valid endpointValue9303_valid endpointPass9302_10
theorem atomReplay9302 : Numerics.SpanFeatureBounds (atomOwner ⟨9302,by decide⟩) (atomSpan ⟨9302,by decide⟩) (atomLeft ⟨9302,by decide⟩) (atomRight ⟨9302,by decide⟩) := by
  have hs : atomSpan ⟨9302,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9302,by decide⟩ = (⟨766349989,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9302,by decide⟩ = (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9302_0_0j0
  · exact n9302_0_0j1
  · exact n9302_0_0j2
  · exact n9302_0_0j3
  · exact n9302_0_0j4
  · exact n9302_0_0j5
  · exact n9302_0_0j6
  · exact n9302_0_0j7
  · exact n9302_0_0j8
  · exact n9302_0_0j9
  · exact n9302_0_0j10
private theorem n9303_0_0j0 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9303_0_0v (by simp) n9303_0_0t0
private theorem n9303_0_0j1 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9303_0_0v (by simp) n9303_0_0t1
private theorem n9303_0_0j2 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9303_0_0v (by simp) n9303_0_0t2
private theorem n9303_0_0j3 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9303_0_0v (by simp) n9303_0_0t3
private theorem n9303_0_0j5 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9303_0_0v (by simp) n9303_0_0t5
private theorem n9303_0_0j6 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9303_0_0v (fun _ => activeSpan135) n9303_0_0t6
private theorem n9303_0_0j7 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9303_0_0v (by simp) n9303_0_0t7
private theorem n9303_0_0j8 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9303_0_0v (by simp) n9303_0_0t8
private theorem n9303_0_0j9 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9303_0_0v (by simp) n9303_0_0t9
private theorem n9303_0_0j4 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9303_valid endpointValue9304_valid endpointPass9303_4
private theorem n9303_0_0j10 : SpanFeatureComponent (atomOwner ⟨9303,by decide⟩) 135 (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) (⟨7484093,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9303_valid endpointValue9304_valid endpointPass9303_10
theorem atomReplay9303 : Numerics.SpanFeatureBounds (atomOwner ⟨9303,by decide⟩) (atomSpan ⟨9303,by decide⟩) (atomLeft ⟨9303,by decide⟩) (atomRight ⟨9303,by decide⟩) := by
  have hs : atomSpan ⟨9303,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9303,by decide⟩ = (⟨1135348963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9303,by decide⟩ = (⟨7484093,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9303_0_0j0
  · exact n9303_0_0j1
  · exact n9303_0_0j2
  · exact n9303_0_0j3
  · exact n9303_0_0j4
  · exact n9303_0_0j5
  · exact n9303_0_0j6
  · exact n9303_0_0j7
  · exact n9303_0_0j8
  · exact n9303_0_0j9
  · exact n9303_0_0j10
private theorem n9304_0_0j0 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9304_0_0v (by simp) n9304_0_0t0
private theorem n9304_0_0j1 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9304_0_0v (by simp) n9304_0_0t1
private theorem n9304_0_0j2 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9304_0_0v (by simp) n9304_0_0t2
private theorem n9304_0_0j3 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9304_0_0v (by simp) n9304_0_0t3
private theorem n9304_0_0j5 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9304_0_0v (by simp) n9304_0_0t5
private theorem n9304_0_0j6 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9304_0_0v (fun _ => activeSpan135) n9304_0_0t6
private theorem n9304_0_0j7 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9304_0_0v (by simp) n9304_0_0t7
private theorem n9304_0_0j8 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9304_0_0v (by simp) n9304_0_0t8
private theorem n9304_0_0j9 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9304_0_0v (by simp) n9304_0_0t9
private theorem n9304_0_0j4 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9304_valid endpointValue9305_valid endpointPass9304_4
private theorem n9304_0_0j10 : SpanFeatureComponent (atomOwner ⟨9304,by decide⟩) 135 (⟨7484093,11059200,by decide,by decide⟩ : ℚ) (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9304_valid endpointValue9305_valid endpointPass9304_10
theorem atomReplay9304 : Numerics.SpanFeatureBounds (atomOwner ⟨9304,by decide⟩) (atomSpan ⟨9304,by decide⟩) (atomLeft ⟨9304,by decide⟩) (atomRight ⟨9304,by decide⟩) := by
  have hs : atomSpan ⟨9304,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9304,by decide⟩ = (⟨7484093,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9304,by decide⟩ = (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9304_0_0j0
  · exact n9304_0_0j1
  · exact n9304_0_0j2
  · exact n9304_0_0j3
  · exact n9304_0_0j4
  · exact n9304_0_0j5
  · exact n9304_0_0j6
  · exact n9304_0_0j7
  · exact n9304_0_0j8
  · exact n9304_0_0j9
  · exact n9304_0_0j10
private theorem n9305_0_0j0 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9305_0_0v (by simp) n9305_0_0t0
private theorem n9305_0_0j1 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9305_0_0v (by simp) n9305_0_0t1
private theorem n9305_0_0j2 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9305_0_0v (by simp) n9305_0_0t2
private theorem n9305_0_0j3 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9305_0_0v (by simp) n9305_0_0t3
private theorem n9305_0_0j5 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9305_0_0v (by simp) n9305_0_0t5
private theorem n9305_0_0j6 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9305_0_0v (fun _ => activeSpan135) n9305_0_0t6
private theorem n9305_0_0j7 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9305_0_0v (by simp) n9305_0_0t7
private theorem n9305_0_0j8 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9305_0_0v (by simp) n9305_0_0t8
private theorem n9305_0_0j9 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9305_0_0v (by simp) n9305_0_0t9
private theorem n9305_0_0j4 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9305_valid endpointValue9306_valid endpointPass9305_4
private theorem n9305_0_0j10 : SpanFeatureComponent (atomOwner ⟨9305,by decide⟩) 135 (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) (⟨141924501,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9305_valid endpointValue9306_valid endpointPass9305_10
theorem atomReplay9305 : Numerics.SpanFeatureBounds (atomOwner ⟨9305,by decide⟩) (atomSpan ⟨9305,by decide⟩) (atomLeft ⟨9305,by decide⟩) (atomRight ⟨9305,by decide⟩) := by
  have hs : atomSpan ⟨9305,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9305,by decide⟩ = (⟨6131053667,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9305,by decide⟩ = (⟨141924501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9305_0_0j0
  · exact n9305_0_0j1
  · exact n9305_0_0j2
  · exact n9305_0_0j3
  · exact n9305_0_0j4
  · exact n9305_0_0j5
  · exact n9305_0_0j6
  · exact n9305_0_0j7
  · exact n9305_0_0j8
  · exact n9305_0_0j9
  · exact n9305_0_0j10
private theorem n9306_0_0j0 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9306_0_0v (by simp) n9306_0_0t0
private theorem n9306_0_0j1 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9306_0_0v (by simp) n9306_0_0t1
private theorem n9306_0_0j2 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9306_0_0v (by simp) n9306_0_0t2
private theorem n9306_0_0j3 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9306_0_0v (by simp) n9306_0_0t3
private theorem n9306_0_0j5 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9306_0_0v (by simp) n9306_0_0t5
private theorem n9306_0_0j6 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9306_0_0v (fun _ => activeSpan135) n9306_0_0t6
private theorem n9306_0_0j7 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9306_0_0v (by simp) n9306_0_0t7
private theorem n9306_0_0j8 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9306_0_0v (by simp) n9306_0_0t8
private theorem n9306_0_0j9 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9306_0_0v (by simp) n9306_0_0t9
private theorem n9306_0_0j4 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9306_valid endpointValue9307_valid endpointPass9306_4
private theorem n9306_0_0j10 : SpanFeatureComponent (atomOwner ⟨9306,by decide⟩) 135 (⟨141924501,209715200,by decide,by decide⟩ : ℚ) (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9306_valid endpointValue9307_valid endpointPass9306_10
theorem atomReplay9306 : Numerics.SpanFeatureBounds (atomOwner ⟨9306,by decide⟩) (atomSpan ⟨9306,by decide⟩) (atomLeft ⟨9306,by decide⟩) (atomRight ⟨9306,by decide⟩) := by
  have hs : atomSpan ⟨9306,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9306,by decide⟩ = (⟨141924501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9306,by decide⟩ = (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9306_0_0j0
  · exact n9306_0_0j1
  · exact n9306_0_0j2
  · exact n9306_0_0j3
  · exact n9306_0_0j4
  · exact n9306_0_0j5
  · exact n9306_0_0j6
  · exact n9306_0_0j7
  · exact n9306_0_0j8
  · exact n9306_0_0j9
  · exact n9306_0_0j10
private theorem n9307_0_0j0 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9307_0_0v (by simp) n9307_0_0t0
private theorem n9307_0_0j1 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9307_0_0v (by simp) n9307_0_0t1
private theorem n9307_0_0j2 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9307_0_0v (by simp) n9307_0_0t2
private theorem n9307_0_0j3 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9307_0_0v (by simp) n9307_0_0t3
private theorem n9307_0_0j5 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9307_0_0v (by simp) n9307_0_0t5
private theorem n9307_0_0j6 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9307_0_0v (fun _ => activeSpan135) n9307_0_0t6
private theorem n9307_0_0j7 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9307_0_0v (by simp) n9307_0_0t7
private theorem n9307_0_0j8 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9307_0_0v (by simp) n9307_0_0t8
private theorem n9307_0_0j9 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9307_0_0v (by simp) n9307_0_0t9
private theorem n9307_0_0j4 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9307_valid endpointValue9308_valid endpointPass9307_4
private theorem n9307_0_0j10 : SpanFeatureComponent (atomOwner ⟨9307,by decide⟩) 135 (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) (⟨479008459,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9307_valid endpointValue9308_valid endpointPass9307_10
theorem atomReplay9307 : Numerics.SpanFeatureBounds (atomOwner ⟨9307,by decide⟩) (atomSpan ⟨9307,by decide⟩) (atomLeft ⟨9307,by decide⟩) (atomRight ⟨9307,by decide⟩) := by
  have hs : atomSpan ⟨9307,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9307,by decide⟩ = (⟨6131223313,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9307,by decide⟩ = (⟨479008459,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9307_0_0j0
  · exact n9307_0_0j1
  · exact n9307_0_0j2
  · exact n9307_0_0j3
  · exact n9307_0_0j4
  · exact n9307_0_0j5
  · exact n9307_0_0j6
  · exact n9307_0_0j7
  · exact n9307_0_0j8
  · exact n9307_0_0j9
  · exact n9307_0_0j10
private theorem n9308_0_0j0 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9308_0_0v (by simp) n9308_0_0t0
private theorem n9308_0_0j1 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9308_0_0v (by simp) n9308_0_0t1
private theorem n9308_0_0j2 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9308_0_0v (by simp) n9308_0_0t2
private theorem n9308_0_0j3 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9308_0_0v (by simp) n9308_0_0t3
private theorem n9308_0_0j5 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9308_0_0v (by simp) n9308_0_0t5
private theorem n9308_0_0j6 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9308_0_0v (fun _ => activeSpan135) n9308_0_0t6
private theorem n9308_0_0j7 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9308_0_0v (by simp) n9308_0_0t7
private theorem n9308_0_0j8 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9308_0_0v (by simp) n9308_0_0t8
private theorem n9308_0_0j9 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9308_0_0v (by simp) n9308_0_0t9
private theorem n9308_0_0j4 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9308_valid endpointValue9309_valid endpointPass9308_4
private theorem n9308_0_0j10 : SpanFeatureComponent (atomOwner ⟨9308,by decide⟩) 135 (⟨479008459,707788800,by decide,by decide⟩ : ℚ) (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9308_valid endpointValue9309_valid endpointPass9308_10
theorem atomReplay9308 : Numerics.SpanFeatureBounds (atomOwner ⟨9308,by decide⟩) (atomSpan ⟨9308,by decide⟩) (atomLeft ⟨9308,by decide⟩) (atomRight ⟨9308,by decide⟩) := by
  have hs : atomSpan ⟨9308,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9308,by decide⟩ = (⟨479008459,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9308,by decide⟩ = (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9308_0_0j0
  · exact n9308_0_0j1
  · exact n9308_0_0j2
  · exact n9308_0_0j3
  · exact n9308_0_0j4
  · exact n9308_0_0j5
  · exact n9308_0_0j6
  · exact n9308_0_0j7
  · exact n9308_0_0j8
  · exact n9308_0_0j9
  · exact n9308_0_0j10
private theorem n9309_0_0j0 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9309_0_0v (by simp) n9309_0_0t0
private theorem n9309_0_0j1 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9309_0_0v (by simp) n9309_0_0t1
private theorem n9309_0_0j2 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9309_0_0v (by simp) n9309_0_0t2
private theorem n9309_0_0j3 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9309_0_0v (by simp) n9309_0_0t3
private theorem n9309_0_0j5 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9309_0_0v (by simp) n9309_0_0t5
private theorem n9309_0_0j6 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9309_0_0v (fun _ => activeSpan135) n9309_0_0t6
private theorem n9309_0_0j7 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9309_0_0v (by simp) n9309_0_0t7
private theorem n9309_0_0j8 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9309_0_0v (by simp) n9309_0_0t8
private theorem n9309_0_0j9 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9309_0_0v (by simp) n9309_0_0t9
private theorem n9309_0_0j4 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9309_valid endpointValue9310_valid endpointPass9309_4
private theorem n9309_0_0j10 : SpanFeatureComponent (atomOwner ⟨9309,by decide⟩) 135 (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9309_valid endpointValue9310_valid endpointPass9309_10
theorem atomReplay9309 : Numerics.SpanFeatureBounds (atomOwner ⟨9309,by decide⟩) (atomSpan ⟨9309,by decide⟩) (atomLeft ⟨9309,by decide⟩) (atomRight ⟨9309,by decide⟩) := by
  have hs : atomSpan ⟨9309,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9309,by decide⟩ = (⟨1135443209,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9309,by decide⟩ = (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9309_0_0j0
  · exact n9309_0_0j1
  · exact n9309_0_0j2
  · exact n9309_0_0j3
  · exact n9309_0_0j4
  · exact n9309_0_0j5
  · exact n9309_0_0j6
  · exact n9309_0_0j7
  · exact n9309_0_0j8
  · exact n9309_0_0j9
  · exact n9309_0_0j10
private theorem n9310_0_0j0 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9310_0_0v (by simp) n9310_0_0t0
private theorem n9310_0_0j1 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9310_0_0v (by simp) n9310_0_0t1
private theorem n9310_0_0j2 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9310_0_0v (by simp) n9310_0_0t2
private theorem n9310_0_0j3 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9310_0_0v (by simp) n9310_0_0t3
private theorem n9310_0_0j5 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9310_0_0v (by simp) n9310_0_0t5
private theorem n9310_0_0j6 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9310_0_0v (fun _ => activeSpan135) n9310_0_0t6
private theorem n9310_0_0j7 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9310_0_0v (by simp) n9310_0_0t7
private theorem n9310_0_0j8 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9310_0_0v (by simp) n9310_0_0t8
private theorem n9310_0_0j9 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9310_0_0v (by simp) n9310_0_0t9
private theorem n9310_0_0j4 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9310_valid endpointValue9311_valid endpointPass9310_4
private theorem n9310_0_0j10 : SpanFeatureComponent (atomOwner ⟨9310,by decide⟩) 135 (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9310_valid endpointValue9311_valid endpointPass9310_10
theorem atomReplay9310 : Numerics.SpanFeatureBounds (atomOwner ⟨9310,by decide⟩) (atomSpan ⟨9310,by decide⟩) (atomLeft ⟨9310,by decide⟩) (atomRight ⟨9310,by decide⟩) := by
  have hs : atomSpan ⟨9310,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9310,by decide⟩ = (⟨766434809,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9310,by decide⟩ = (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9310_0_0j0
  · exact n9310_0_0j1
  · exact n9310_0_0j2
  · exact n9310_0_0j3
  · exact n9310_0_0j4
  · exact n9310_0_0j5
  · exact n9310_0_0j6
  · exact n9310_0_0j7
  · exact n9310_0_0j8
  · exact n9310_0_0j9
  · exact n9310_0_0j10
private theorem n9311_0_0j0 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9311_0_0v (by simp) n9311_0_0t0
private theorem n9311_0_0j1 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9311_0_0v (by simp) n9311_0_0t1
private theorem n9311_0_0j2 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9311_0_0v (by simp) n9311_0_0t2
private theorem n9311_0_0j3 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9311_0_0v (by simp) n9311_0_0t3
private theorem n9311_0_0j5 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9311_0_0v (by simp) n9311_0_0t5
private theorem n9311_0_0j6 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9311_0_0v (fun _ => activeSpan135) n9311_0_0t6
private theorem n9311_0_0j7 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9311_0_0v (by simp) n9311_0_0t7
private theorem n9311_0_0j8 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9311_0_0v (by simp) n9311_0_0t8
private theorem n9311_0_0j9 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9311_0_0v (by simp) n9311_0_0t9
private theorem n9311_0_0j4 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9311_valid endpointValue9312_valid endpointPass9311_4
private theorem n9311_0_0j10 : SpanFeatureComponent (atomOwner ⟨9311,by decide⟩) 135 (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) (⟨443551,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9311_valid endpointValue9312_valid endpointPass9311_10
theorem atomReplay9311 : Numerics.SpanFeatureBounds (atomOwner ⟨9311,by decide⟩) (atomSpan ⟨9311,by decide⟩) (atomLeft ⟨9311,by decide⟩) (atomRight ⟨9311,by decide⟩) := by
  have hs : atomSpan ⟨9311,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9311,by decide⟩ = (⟨30657818521,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9311,by decide⟩ = (⟨443551,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9311_0_0j0
  · exact n9311_0_0j1
  · exact n9311_0_0j2
  · exact n9311_0_0j3
  · exact n9311_0_0j4
  · exact n9311_0_0j5
  · exact n9311_0_0j6
  · exact n9311_0_0j7
  · exact n9311_0_0j8
  · exact n9311_0_0j9
  · exact n9311_0_0j10

theorem replayPart290 : CoversIndices AtomReplayed 9280 9312 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9280 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9280
  · intro h
    exact atomReplay9281
  · intro h
    exact atomReplay9282
  · intro h
    exact atomReplay9283
  · intro h
    exact atomReplay9284
  · intro h
    exact atomReplay9285
  · intro h
    exact atomReplay9286
  · intro h
    exact atomReplay9287
  · intro h
    exact atomReplay9288
  · intro h
    exact atomReplay9289
  · intro h
    exact atomReplay9290
  · intro h
    exact atomReplay9291
  · intro h
    exact atomReplay9292
  · intro h
    exact atomReplay9293
  · intro h
    exact atomReplay9294
  · intro h
    exact atomReplay9295
  · intro h
    exact atomReplay9296
  · intro h
    exact atomReplay9297
  · intro h
    exact atomReplay9298
  · intro h
    exact atomReplay9299
  · intro h
    exact atomReplay9300
  · intro h
    exact atomReplay9301
  · intro h
    exact atomReplay9302
  · intro h
    exact atomReplay9303
  · intro h
    exact atomReplay9304
  · intro h
    exact atomReplay9305
  · intro h
    exact atomReplay9306
  · intro h
    exact atomReplay9307
  · intro h
    exact atomReplay9308
  · intro h
    exact atomReplay9309
  · intro h
    exact atomReplay9310
  · intro h
    exact atomReplay9311
end Frankl.CertificateFeature
