import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part158
import Frankl.CertificateFeatureReplay.Part156
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5056_0_0j0 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5056_0_0v (by simp) n5056_0_0t0
private theorem n5056_0_0j1 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5056_0_0v (by simp) n5056_0_0t1
private theorem n5056_0_0j2 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5056_0_0v (by simp) n5056_0_0t2
private theorem n5056_0_0j3 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5056_0_0v (by simp) n5056_0_0t3
private theorem n5056_0_0j5 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5056_0_0v (by simp) n5056_0_0t5
private theorem n5056_0_0j6 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5056_0_0v (fun _ => activeSpan128) n5056_0_0t6
private theorem n5056_0_0j7 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5056_0_0v (by simp) n5056_0_0t7
private theorem n5056_0_0j8 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5056_0_0v (by simp) n5056_0_0t8
private theorem n5056_0_0j9 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5056_0_0v (by simp) n5056_0_0t9
private theorem n5056_0_0j4 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5056_valid endpointValue5057_valid endpointPass5056_4
private theorem n5056_0_0j10 : SpanFeatureComponent (atomOwner ⟨5056,by decide⟩) 128 (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5056_valid endpointValue5057_valid endpointPass5056_10
theorem atomReplay5056 : Numerics.SpanFeatureBounds (atomOwner ⟨5056,by decide⟩) (atomSpan ⟨5056,by decide⟩) (atomLeft ⟨5056,by decide⟩) (atomRight ⟨5056,by decide⟩) := by
  have hs : atomSpan ⟨5056,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5056,by decide⟩ = (⟨1075815413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5056,by decide⟩ = (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5056_0_0j0
  · exact n5056_0_0j1
  · exact n5056_0_0j2
  · exact n5056_0_0j3
  · exact n5056_0_0j4
  · exact n5056_0_0j5
  · exact n5056_0_0j6
  · exact n5056_0_0j7
  · exact n5056_0_0j8
  · exact n5056_0_0j9
  · exact n5056_0_0j10
private theorem n5057_0_0j0 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5057_0_0v (by simp) n5057_0_0t0
private theorem n5057_0_0j1 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5057_0_0v (by simp) n5057_0_0t1
private theorem n5057_0_0j2 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5057_0_0v (by simp) n5057_0_0t2
private theorem n5057_0_0j3 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5057_0_0v (by simp) n5057_0_0t3
private theorem n5057_0_0j5 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5057_0_0v (by simp) n5057_0_0t5
private theorem n5057_0_0j6 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5057_0_0v (fun _ => activeSpan128) n5057_0_0t6
private theorem n5057_0_0j7 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5057_0_0v (by simp) n5057_0_0t7
private theorem n5057_0_0j8 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5057_0_0v (by simp) n5057_0_0t8
private theorem n5057_0_0j9 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5057_0_0v (by simp) n5057_0_0t9
private theorem n5057_0_0j4 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5057_valid endpointValue5058_valid endpointPass5057_4
private theorem n5057_0_0j10 : SpanFeatureComponent (atomOwner ⟨5057,by decide⟩) 128 (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5057_valid endpointValue5058_valid endpointPass5057_10
theorem atomReplay5057 : Numerics.SpanFeatureBounds (atomOwner ⟨5057,by decide⟩) (atomSpan ⟨5057,by decide⟩) (atomLeft ⟨5057,by decide⟩) (atomRight ⟨5057,by decide⟩) := by
  have hs : atomSpan ⟨5057,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5057,by decide⟩ = (⟨3630925531,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5057,by decide⟩ = (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5057_0_0j0
  · exact n5057_0_0j1
  · exact n5057_0_0j2
  · exact n5057_0_0j3
  · exact n5057_0_0j4
  · exact n5057_0_0j5
  · exact n5057_0_0j6
  · exact n5057_0_0j7
  · exact n5057_0_0j8
  · exact n5057_0_0j9
  · exact n5057_0_0j10
private theorem n5058_0_0j0 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5058_0_0v (by simp) n5058_0_0t0
private theorem n5058_0_0j1 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5058_0_0v (by simp) n5058_0_0t1
private theorem n5058_0_0j2 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5058_0_0v (by simp) n5058_0_0t2
private theorem n5058_0_0j3 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5058_0_0v (by simp) n5058_0_0t3
private theorem n5058_0_0j5 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5058_0_0v (by simp) n5058_0_0t5
private theorem n5058_0_0j6 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5058_0_0v (fun _ => activeSpan128) n5058_0_0t6
private theorem n5058_0_0j7 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5058_0_0v (by simp) n5058_0_0t7
private theorem n5058_0_0j8 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5058_0_0v (by simp) n5058_0_0t8
private theorem n5058_0_0j9 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5058_0_0v (by simp) n5058_0_0t9
private theorem n5058_0_0j4 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5058_valid endpointValue5059_valid endpointPass5058_4
private theorem n5058_0_0j10 : SpanFeatureComponent (atomOwner ⟨5058,by decide⟩) 128 (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) (⟨16810291,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5058_valid endpointValue5059_valid endpointPass5058_10
theorem atomReplay5058 : Numerics.SpanFeatureBounds (atomOwner ⟨5058,by decide⟩) (atomSpan ⟨5058,by decide⟩) (atomLeft ⟨5058,by decide⟩) (atomRight ⟨5058,by decide⟩) := by
  have hs : atomSpan ⟨5058,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5058,by decide⟩ = (⟨29047793149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5058,by decide⟩ = (⟨16810291,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5058_0_0j0
  · exact n5058_0_0j1
  · exact n5058_0_0j2
  · exact n5058_0_0j3
  · exact n5058_0_0j4
  · exact n5058_0_0j5
  · exact n5058_0_0j6
  · exact n5058_0_0j7
  · exact n5058_0_0j8
  · exact n5058_0_0j9
  · exact n5058_0_0j10
private theorem n5059_0_0j0 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5059_0_0v (by simp) n5059_0_0t0
private theorem n5059_0_0j1 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5059_0_0v (by simp) n5059_0_0t1
private theorem n5059_0_0j2 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5059_0_0v (by simp) n5059_0_0t2
private theorem n5059_0_0j3 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5059_0_0v (by simp) n5059_0_0t3
private theorem n5059_0_0j5 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5059_0_0v (by simp) n5059_0_0t5
private theorem n5059_0_0j6 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5059_0_0v (fun _ => activeSpan128) n5059_0_0t6
private theorem n5059_0_0j7 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5059_0_0v (by simp) n5059_0_0t7
private theorem n5059_0_0j8 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5059_0_0v (by simp) n5059_0_0t8
private theorem n5059_0_0j9 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5059_0_0v (by simp) n5059_0_0t9
private theorem n5059_0_0j4 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5059_valid endpointValue5060_valid endpointPass5059_4
private theorem n5059_0_0j10 : SpanFeatureComponent (atomOwner ⟨5059,by decide⟩) 128 (⟨16810291,26214400,by decide,by decide⟩ : ℚ) (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5059_valid endpointValue5060_valid endpointPass5059_10
theorem atomReplay5059 : Numerics.SpanFeatureBounds (atomOwner ⟨5059,by decide⟩) (atomSpan ⟨5059,by decide⟩) (atomLeft ⟨5059,by decide⟩) (atomRight ⟨5059,by decide⟩) := by
  have hs : atomSpan ⟨5059,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5059,by decide⟩ = (⟨16810291,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5059,by decide⟩ = (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5059_0_0j0
  · exact n5059_0_0j1
  · exact n5059_0_0j2
  · exact n5059_0_0j3
  · exact n5059_0_0j4
  · exact n5059_0_0j5
  · exact n5059_0_0j6
  · exact n5059_0_0j7
  · exact n5059_0_0j8
  · exact n5059_0_0j9
  · exact n5059_0_0j10
private theorem n5060_0_0j0 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5060_0_0v (by simp) n5060_0_0t0
private theorem n5060_0_0j1 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5060_0_0v (by simp) n5060_0_0t1
private theorem n5060_0_0j2 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5060_0_0v (by simp) n5060_0_0t2
private theorem n5060_0_0j3 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5060_0_0v (by simp) n5060_0_0t3
private theorem n5060_0_0j5 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5060_0_0v (by simp) n5060_0_0t5
private theorem n5060_0_0j6 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5060_0_0v (fun _ => activeSpan128) n5060_0_0t6
private theorem n5060_0_0j7 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5060_0_0v (by simp) n5060_0_0t7
private theorem n5060_0_0j8 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5060_0_0v (by simp) n5060_0_0t8
private theorem n5060_0_0j9 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5060_0_0v (by simp) n5060_0_0t9
private theorem n5060_0_0j4 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5060_valid endpointValue5061_valid endpointPass5060_4
private theorem n5060_0_0j10 : SpanFeatureComponent (atomOwner ⟨5060,by decide⟩) 128 (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5060_valid endpointValue5061_valid endpointPass5060_10
theorem atomReplay5060 : Numerics.SpanFeatureBounds (atomOwner ⟨5060,by decide⟩) (atomSpan ⟨5060,by decide⟩) (atomLeft ⟨5060,by decide⟩) (atomRight ⟨5060,by decide⟩) := by
  have hs : atomSpan ⟨5060,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5060,by decide⟩ = (⟨29048573339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5060,by decide⟩ = (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5060_0_0j0
  · exact n5060_0_0j1
  · exact n5060_0_0j2
  · exact n5060_0_0j3
  · exact n5060_0_0j4
  · exact n5060_0_0j5
  · exact n5060_0_0j6
  · exact n5060_0_0j7
  · exact n5060_0_0j8
  · exact n5060_0_0j9
  · exact n5060_0_0j10
private theorem n5061_0_0j0 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5061_0_0v (by simp) n5061_0_0t0
private theorem n5061_0_0j1 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5061_0_0v (by simp) n5061_0_0t1
private theorem n5061_0_0j2 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5061_0_0v (by simp) n5061_0_0t2
private theorem n5061_0_0j3 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5061_0_0v (by simp) n5061_0_0t3
private theorem n5061_0_0j5 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5061_0_0v (by simp) n5061_0_0t5
private theorem n5061_0_0j6 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5061_0_0v (fun _ => activeSpan128) n5061_0_0t6
private theorem n5061_0_0j7 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5061_0_0v (by simp) n5061_0_0t7
private theorem n5061_0_0j8 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5061_0_0v (by simp) n5061_0_0t8
private theorem n5061_0_0j9 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5061_0_0v (by simp) n5061_0_0t9
private theorem n5061_0_0j4 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5061_valid endpointValue5062_valid endpointPass5061_4
private theorem n5061_0_0j10 : SpanFeatureComponent (atomOwner ⟨5061,by decide⟩) 128 (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5061_valid endpointValue5062_valid endpointPass5061_10
theorem atomReplay5061 : Numerics.SpanFeatureBounds (atomOwner ⟨5061,by decide⟩) (atomSpan ⟨5061,by decide⟩) (atomLeft ⟨5061,by decide⟩) (atomRight ⟨5061,by decide⟩) := by
  have hs : atomSpan ⟨5061,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5061,by decide⟩ = (⟨3631120577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5061,by decide⟩ = (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5061_0_0j0
  · exact n5061_0_0j1
  · exact n5061_0_0j2
  · exact n5061_0_0j3
  · exact n5061_0_0j4
  · exact n5061_0_0j5
  · exact n5061_0_0j6
  · exact n5061_0_0j7
  · exact n5061_0_0j8
  · exact n5061_0_0j9
  · exact n5061_0_0j10
private theorem n5062_0_0j0 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5062_0_0v (by simp) n5062_0_0t0
private theorem n5062_0_0j1 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5062_0_0v (by simp) n5062_0_0t1
private theorem n5062_0_0j2 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5062_0_0v (by simp) n5062_0_0t2
private theorem n5062_0_0j3 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5062_0_0v (by simp) n5062_0_0t3
private theorem n5062_0_0j5 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5062_0_0v (by simp) n5062_0_0t5
private theorem n5062_0_0j6 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5062_0_0v (fun _ => activeSpan128) n5062_0_0t6
private theorem n5062_0_0j7 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5062_0_0v (by simp) n5062_0_0t7
private theorem n5062_0_0j8 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5062_0_0v (by simp) n5062_0_0t8
private theorem n5062_0_0j9 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5062_0_0v (by simp) n5062_0_0t9
private theorem n5062_0_0j4 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5062_valid endpointValue5063_valid endpointPass5062_4
private theorem n5062_0_0j10 : SpanFeatureComponent (atomOwner ⟨5062,by decide⟩) 128 (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) (⟨3463,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5062_valid endpointValue5063_valid endpointPass5062_10
theorem atomReplay5062 : Numerics.SpanFeatureBounds (atomOwner ⟨5062,by decide⟩) (atomSpan ⟨5062,by decide⟩) (atomLeft ⟨5062,by decide⟩) (atomRight ⟨5062,by decide⟩) := by
  have hs : atomSpan ⟨5062,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5062,by decide⟩ = (⟨1075902099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5062,by decide⟩ = (⟨3463,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5062_0_0j0
  · exact n5062_0_0j1
  · exact n5062_0_0j2
  · exact n5062_0_0j3
  · exact n5062_0_0j4
  · exact n5062_0_0j5
  · exact n5062_0_0j6
  · exact n5062_0_0j7
  · exact n5062_0_0j8
  · exact n5062_0_0j9
  · exact n5062_0_0j10
private theorem n5063_0_0j0 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5063_0_0v (by simp) n5063_0_0t0
private theorem n5063_0_0j1 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5063_0_0v (by simp) n5063_0_0t1
private theorem n5063_0_0j2 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5063_0_0v (by simp) n5063_0_0t2
private theorem n5063_0_0j3 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5063_0_0v (by simp) n5063_0_0t3
private theorem n5063_0_0j5 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5063_0_0v (by simp) n5063_0_0t5
private theorem n5063_0_0j6 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5063_0_0v (fun _ => activeSpan128) n5063_0_0t6
private theorem n5063_0_0j7 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5063_0_0v (by simp) n5063_0_0t7
private theorem n5063_0_0j8 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5063_0_0v (by simp) n5063_0_0t8
private theorem n5063_0_0j9 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5063_0_0v (by simp) n5063_0_0t9
private theorem n5063_0_0j4 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5063_valid endpointValue5064_valid endpointPass5063_4
private theorem n5063_0_0j10 : SpanFeatureComponent (atomOwner ⟨5063,by decide⟩) 128 (⟨3463,5400,by decide,by decide⟩ : ℚ) (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5063_valid endpointValue5064_valid endpointPass5063_10
theorem atomReplay5063 : Numerics.SpanFeatureBounds (atomOwner ⟨5063,by decide⟩) (atomSpan ⟨5063,by decide⟩) (atomLeft ⟨5063,by decide⟩) (atomRight ⟨5063,by decide⟩) := by
  have hs : atomSpan ⟨5063,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5063,by decide⟩ = (⟨3463,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5063,by decide⟩ = (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5063_0_0j0
  · exact n5063_0_0j1
  · exact n5063_0_0j2
  · exact n5063_0_0j3
  · exact n5063_0_0j4
  · exact n5063_0_0j5
  · exact n5063_0_0j6
  · exact n5063_0_0j7
  · exact n5063_0_0j8
  · exact n5063_0_0j9
  · exact n5063_0_0j10
private theorem n5064_0_0j0 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5064_0_0v (by simp) n5064_0_0t0
private theorem n5064_0_0j1 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5064_0_0v (by simp) n5064_0_0t1
private theorem n5064_0_0j2 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5064_0_0v (by simp) n5064_0_0t2
private theorem n5064_0_0j3 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5064_0_0v (by simp) n5064_0_0t3
private theorem n5064_0_0j5 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5064_0_0v (by simp) n5064_0_0t5
private theorem n5064_0_0j6 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5064_0_0v (fun _ => activeSpan128) n5064_0_0t6
private theorem n5064_0_0j7 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5064_0_0v (by simp) n5064_0_0t7
private theorem n5064_0_0j8 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5064_0_0v (by simp) n5064_0_0t8
private theorem n5064_0_0j9 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5064_0_0v (by simp) n5064_0_0t9
private theorem n5064_0_0j4 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5064_valid endpointValue5065_valid endpointPass5064_4
private theorem n5064_0_0j10 : SpanFeatureComponent (atomOwner ⟨5064,by decide⟩) 128 (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) (⟨134493229,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5064_valid endpointValue5065_valid endpointPass5064_10
theorem atomReplay5064 : Numerics.SpanFeatureBounds (atomOwner ⟨5064,by decide⟩) (atomSpan ⟨5064,by decide⟩) (atomLeft ⟨5064,by decide⟩) (atomRight ⟨5064,by decide⟩) := by
  have hs : atomSpan ⟨5064,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5064,by decide⟩ = (⟨29050143103,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5064,by decide⟩ = (⟨134493229,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5064_0_0j0
  · exact n5064_0_0j1
  · exact n5064_0_0j2
  · exact n5064_0_0j3
  · exact n5064_0_0j4
  · exact n5064_0_0j5
  · exact n5064_0_0j6
  · exact n5064_0_0j7
  · exact n5064_0_0j8
  · exact n5064_0_0j9
  · exact n5064_0_0j10
private theorem n5065_0_0j0 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5065_0_0v (by simp) n5065_0_0t0
private theorem n5065_0_0j1 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5065_0_0v (by simp) n5065_0_0t1
private theorem n5065_0_0j2 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5065_0_0v (by simp) n5065_0_0t2
private theorem n5065_0_0j3 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5065_0_0v (by simp) n5065_0_0t3
private theorem n5065_0_0j5 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5065_0_0v (by simp) n5065_0_0t5
private theorem n5065_0_0j6 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5065_0_0v (fun _ => activeSpan128) n5065_0_0t6
private theorem n5065_0_0j7 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5065_0_0v (by simp) n5065_0_0t7
private theorem n5065_0_0j8 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5065_0_0v (by simp) n5065_0_0t8
private theorem n5065_0_0j9 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5065_0_0v (by simp) n5065_0_0t9
private theorem n5065_0_0j4 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5065_valid endpointValue5066_valid endpointPass5065_4
private theorem n5065_0_0j10 : SpanFeatureComponent (atomOwner ⟨5065,by decide⟩) 128 (⟨134493229,209715200,by decide,by decide⟩ : ℚ) (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5065_valid endpointValue5066_valid endpointPass5065_10
theorem atomReplay5065 : Numerics.SpanFeatureBounds (atomOwner ⟨5065,by decide⟩) (atomSpan ⟨5065,by decide⟩) (atomLeft ⟨5065,by decide⟩) (atomRight ⟨5065,by decide⟩) := by
  have hs : atomSpan ⟨5065,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5065,by decide⟩ = (⟨134493229,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5065,by decide⟩ = (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5065_0_0j0
  · exact n5065_0_0j1
  · exact n5065_0_0j2
  · exact n5065_0_0j3
  · exact n5065_0_0j4
  · exact n5065_0_0j5
  · exact n5065_0_0j6
  · exact n5065_0_0j7
  · exact n5065_0_0j8
  · exact n5065_0_0j9
  · exact n5065_0_0j10
private theorem n5066_0_0j0 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5066_0_0v (by simp) n5066_0_0t0
private theorem n5066_0_0j1 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5066_0_0v (by simp) n5066_0_0t1
private theorem n5066_0_0j2 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5066_0_0v (by simp) n5066_0_0t2
private theorem n5066_0_0j3 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5066_0_0v (by simp) n5066_0_0t3
private theorem n5066_0_0j5 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5066_0_0v (by simp) n5066_0_0t5
private theorem n5066_0_0j6 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5066_0_0v (fun _ => activeSpan128) n5066_0_0t6
private theorem n5066_0_0j7 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5066_0_0v (by simp) n5066_0_0t7
private theorem n5066_0_0j8 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5066_0_0v (by simp) n5066_0_0t8
private theorem n5066_0_0j9 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5066_0_0v (by simp) n5066_0_0t9
private theorem n5066_0_0j4 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5066_valid endpointValue5067_valid endpointPass5066_4
private theorem n5066_0_0j10 : SpanFeatureComponent (atomOwner ⟨5066,by decide⟩) 128 (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) (⟨453927007,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5066_valid endpointValue5067_valid endpointPass5066_10
theorem atomReplay5066 : Numerics.SpanFeatureBounds (atomOwner ⟨5066,by decide⟩) (atomSpan ⟨5066,by decide⟩) (atomLeft ⟨5066,by decide⟩) (atomRight ⟨5066,by decide⟩) := by
  have hs : atomSpan ⟨5066,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5066,by decide⟩ = (⟨29050932581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5066,by decide⟩ = (⟨453927007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5066_0_0j0
  · exact n5066_0_0j1
  · exact n5066_0_0j2
  · exact n5066_0_0j3
  · exact n5066_0_0j4
  · exact n5066_0_0j5
  · exact n5066_0_0j6
  · exact n5066_0_0j7
  · exact n5066_0_0j8
  · exact n5066_0_0j9
  · exact n5066_0_0j10
private theorem n5067_0_0j0 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5067_0_0v (by simp) n5067_0_0t0
private theorem n5067_0_0j1 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5067_0_0v (by simp) n5067_0_0t1
private theorem n5067_0_0j2 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5067_0_0v (by simp) n5067_0_0t2
private theorem n5067_0_0j3 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5067_0_0v (by simp) n5067_0_0t3
private theorem n5067_0_0j5 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5067_0_0v (by simp) n5067_0_0t5
private theorem n5067_0_0j6 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5067_0_0v (fun _ => activeSpan128) n5067_0_0t6
private theorem n5067_0_0j7 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5067_0_0v (by simp) n5067_0_0t7
private theorem n5067_0_0j8 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5067_0_0v (by simp) n5067_0_0t8
private theorem n5067_0_0j9 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5067_0_0v (by simp) n5067_0_0t9
private theorem n5067_0_0j4 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5067_valid endpointValue5068_valid endpointPass5067_4
private theorem n5067_0_0j10 : SpanFeatureComponent (atomOwner ⟨5067,by decide⟩) 128 (⟨453927007,707788800,by decide,by decide⟩ : ℚ) (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5067_valid endpointValue5068_valid endpointPass5067_10
theorem atomReplay5067 : Numerics.SpanFeatureBounds (atomOwner ⟨5067,by decide⟩) (atomSpan ⟨5067,by decide⟩) (atomLeft ⟨5067,by decide⟩) (atomRight ⟨5067,by decide⟩) := by
  have hs : atomSpan ⟨5067,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5067,by decide⟩ = (⟨453927007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5067,by decide⟩ = (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5067_0_0j0
  · exact n5067_0_0j1
  · exact n5067_0_0j2
  · exact n5067_0_0j3
  · exact n5067_0_0j4
  · exact n5067_0_0j5
  · exact n5067_0_0j6
  · exact n5067_0_0j7
  · exact n5067_0_0j8
  · exact n5067_0_0j9
  · exact n5067_0_0j10
private theorem n5068_0_0j0 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5068_0_0v (by simp) n5068_0_0t0
private theorem n5068_0_0j1 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5068_0_0v (by simp) n5068_0_0t1
private theorem n5068_0_0j2 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5068_0_0v (by simp) n5068_0_0t2
private theorem n5068_0_0j3 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5068_0_0v (by simp) n5068_0_0t3
private theorem n5068_0_0j5 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5068_0_0v (by simp) n5068_0_0t5
private theorem n5068_0_0j6 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5068_0_0v (fun _ => activeSpan128) n5068_0_0t6
private theorem n5068_0_0j7 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5068_0_0v (by simp) n5068_0_0t7
private theorem n5068_0_0j8 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5068_0_0v (by simp) n5068_0_0t8
private theorem n5068_0_0j9 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5068_0_0v (by simp) n5068_0_0t9
private theorem n5068_0_0j4 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5068_valid endpointValue5069_valid endpointPass5068_4
private theorem n5068_0_0j10 : SpanFeatureComponent (atomOwner ⟨5068,by decide⟩) 128 (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5068_valid endpointValue5069_valid endpointPass5068_10
theorem atomReplay5068 : Numerics.SpanFeatureBounds (atomOwner ⟨5068,by decide⟩) (atomSpan ⟨5068,by decide⟩) (atomLeft ⟨5068,by decide⟩) (atomRight ⟨5068,by decide⟩) := by
  have hs : atomSpan ⟨5068,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5068,by decide⟩ = (⟨1075989817,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5068,by decide⟩ = (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5068_0_0j0
  · exact n5068_0_0j1
  · exact n5068_0_0j2
  · exact n5068_0_0j3
  · exact n5068_0_0j4
  · exact n5068_0_0j5
  · exact n5068_0_0j6
  · exact n5068_0_0j7
  · exact n5068_0_0j8
  · exact n5068_0_0j9
  · exact n5068_0_0j10
private theorem n5069_0_0j0 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5069_0_0v (by simp) n5069_0_0t0
private theorem n5069_0_0j1 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5069_0_0v (by simp) n5069_0_0t1
private theorem n5069_0_0j2 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5069_0_0v (by simp) n5069_0_0t2
private theorem n5069_0_0j3 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5069_0_0v (by simp) n5069_0_0t3
private theorem n5069_0_0j5 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5069_0_0v (by simp) n5069_0_0t5
private theorem n5069_0_0j6 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5069_0_0v (fun _ => activeSpan128) n5069_0_0t6
private theorem n5069_0_0j7 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5069_0_0v (by simp) n5069_0_0t7
private theorem n5069_0_0j8 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5069_0_0v (by simp) n5069_0_0t8
private theorem n5069_0_0j9 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5069_0_0v (by simp) n5069_0_0t9
private theorem n5069_0_0j4 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5069_valid endpointValue5070_valid endpointPass5069_4
private theorem n5069_0_0j10 : SpanFeatureComponent (atomOwner ⟨5069,by decide⟩) 128 (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5069_valid endpointValue5070_valid endpointPass5069_10
theorem atomReplay5069 : Numerics.SpanFeatureBounds (atomOwner ⟨5069,by decide⟩) (atomSpan ⟨5069,by decide⟩) (atomLeft ⟨5069,by decide⟩) (atomRight ⟨5069,by decide⟩) := by
  have hs : atomSpan ⟨5069,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5069,by decide⟩ = (⟨3631515301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5069,by decide⟩ = (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5069_0_0j0
  · exact n5069_0_0j1
  · exact n5069_0_0j2
  · exact n5069_0_0j3
  · exact n5069_0_0j4
  · exact n5069_0_0j5
  · exact n5069_0_0j6
  · exact n5069_0_0j7
  · exact n5069_0_0j8
  · exact n5069_0_0j9
  · exact n5069_0_0j10
private theorem n5070_0_0j0 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5070_0_0v (by simp) n5070_0_0t0
private theorem n5070_0_0j1 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5070_0_0v (by simp) n5070_0_0t1
private theorem n5070_0_0j2 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5070_0_0v (by simp) n5070_0_0t2
private theorem n5070_0_0j3 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5070_0_0v (by simp) n5070_0_0t3
private theorem n5070_0_0j5 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5070_0_0v (by simp) n5070_0_0t5
private theorem n5070_0_0j6 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5070_0_0v (fun _ => activeSpan128) n5070_0_0t6
private theorem n5070_0_0j7 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5070_0_0v (by simp) n5070_0_0t7
private theorem n5070_0_0j8 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5070_0_0v (by simp) n5070_0_0t8
private theorem n5070_0_0j9 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5070_0_0v (by simp) n5070_0_0t9
private theorem n5070_0_0j4 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5070_valid endpointValue5071_valid endpointPass5070_4
private theorem n5070_0_0j10 : SpanFeatureComponent (atomOwner ⟨5070,by decide⟩) 128 (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) (⟨2101629,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5070_valid endpointValue5071_valid endpointPass5070_10
theorem atomReplay5070 : Numerics.SpanFeatureBounds (atomOwner ⟨5070,by decide⟩) (atomSpan ⟨5070,by decide⟩) (atomLeft ⟨5070,by decide⟩) (atomRight ⟨5070,by decide⟩) := by
  have hs : atomSpan ⟨5070,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5070,by decide⟩ = (⟨29052520489,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5070,by decide⟩ = (⟨2101629,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5070_0_0j0
  · exact n5070_0_0j1
  · exact n5070_0_0j2
  · exact n5070_0_0j3
  · exact n5070_0_0j4
  · exact n5070_0_0j5
  · exact n5070_0_0j6
  · exact n5070_0_0j7
  · exact n5070_0_0j8
  · exact n5070_0_0j9
  · exact n5070_0_0j10
private theorem n5071_0_0j0 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5071_0_0v (by simp) n5071_0_0t0
private theorem n5071_0_0j1 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5071_0_0v (by simp) n5071_0_0t1
private theorem n5071_0_0j2 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5071_0_0v (by simp) n5071_0_0t2
private theorem n5071_0_0j3 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5071_0_0v (by simp) n5071_0_0t3
private theorem n5071_0_0j5 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5071_0_0v (by simp) n5071_0_0t5
private theorem n5071_0_0j6 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5071_0_0v (fun _ => activeSpan128) n5071_0_0t6
private theorem n5071_0_0j7 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5071_0_0v (by simp) n5071_0_0t7
private theorem n5071_0_0j8 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5071_0_0v (by simp) n5071_0_0t8
private theorem n5071_0_0j9 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5071_0_0v (by simp) n5071_0_0t9
private theorem n5071_0_0j4 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5071_valid endpointValue5072_valid endpointPass5071_4
private theorem n5071_0_0j10 : SpanFeatureComponent (atomOwner ⟨5071,by decide⟩) 128 (⟨2101629,3276800,by decide,by decide⟩ : ℚ) (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5071_valid endpointValue5072_valid endpointPass5071_10
theorem atomReplay5071 : Numerics.SpanFeatureBounds (atomOwner ⟨5071,by decide⟩) (atomSpan ⟨5071,by decide⟩) (atomLeft ⟨5071,by decide⟩) (atomRight ⟨5071,by decide⟩) := by
  have hs : atomSpan ⟨5071,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5071,by decide⟩ = (⟨2101629,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5071,by decide⟩ = (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5071_0_0j0
  · exact n5071_0_0j1
  · exact n5071_0_0j2
  · exact n5071_0_0j3
  · exact n5071_0_0j4
  · exact n5071_0_0j5
  · exact n5071_0_0j6
  · exact n5071_0_0j7
  · exact n5071_0_0j8
  · exact n5071_0_0j9
  · exact n5071_0_0j10
private theorem n5072_0_0j0 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5072_0_0v (by simp) n5072_0_0t0
private theorem n5072_0_0j1 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5072_0_0v (by simp) n5072_0_0t1
private theorem n5072_0_0j2 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5072_0_0v (by simp) n5072_0_0t2
private theorem n5072_0_0j3 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5072_0_0v (by simp) n5072_0_0t3
private theorem n5072_0_0j5 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5072_0_0v (by simp) n5072_0_0t5
private theorem n5072_0_0j6 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5072_0_0v (fun _ => activeSpan128) n5072_0_0t6
private theorem n5072_0_0j7 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5072_0_0v (by simp) n5072_0_0t7
private theorem n5072_0_0j8 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5072_0_0v (by simp) n5072_0_0t8
private theorem n5072_0_0j9 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5072_0_0v (by simp) n5072_0_0t9
private theorem n5072_0_0j4 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5072_valid endpointValue5073_valid endpointPass5072_4
private theorem n5072_0_0j10 : SpanFeatureComponent (atomOwner ⟨5072,by decide⟩) 128 (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5072_valid endpointValue5073_valid endpointPass5072_10
theorem atomReplay5072 : Numerics.SpanFeatureBounds (atomOwner ⟨5072,by decide⟩) (atomSpan ⟨5072,by decide⟩) (atomLeft ⟨5072,by decide⟩) (atomRight ⟨5072,by decide⟩) := by
  have hs : atomSpan ⟨5072,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5072,by decide⟩ = (⟨29053318823,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5072,by decide⟩ = (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5072_0_0j0
  · exact n5072_0_0j1
  · exact n5072_0_0j2
  · exact n5072_0_0j3
  · exact n5072_0_0j4
  · exact n5072_0_0j5
  · exact n5072_0_0j6
  · exact n5072_0_0j7
  · exact n5072_0_0j8
  · exact n5072_0_0j9
  · exact n5072_0_0j10
private theorem n5073_0_0j0 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5073_0_0v (by simp) n5073_0_0t0
private theorem n5073_0_0j1 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5073_0_0v (by simp) n5073_0_0t1
private theorem n5073_0_0j2 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5073_0_0v (by simp) n5073_0_0t2
private theorem n5073_0_0j3 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5073_0_0v (by simp) n5073_0_0t3
private theorem n5073_0_0j5 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5073_0_0v (by simp) n5073_0_0t5
private theorem n5073_0_0j6 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5073_0_0v (fun _ => activeSpan128) n5073_0_0t6
private theorem n5073_0_0j7 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5073_0_0v (by simp) n5073_0_0t7
private theorem n5073_0_0j8 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5073_0_0v (by simp) n5073_0_0t8
private theorem n5073_0_0j9 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5073_0_0v (by simp) n5073_0_0t9
private theorem n5073_0_0j4 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5073_valid endpointValue5074_valid endpointPass5073_4
private theorem n5073_0_0j10 : SpanFeatureComponent (atomOwner ⟨5073,by decide⟩) 128 (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5073_valid endpointValue5074_valid endpointPass5073_10
theorem atomReplay5073 : Numerics.SpanFeatureBounds (atomOwner ⟨5073,by decide⟩) (atomSpan ⟨5073,by decide⟩) (atomLeft ⟨5073,by decide⟩) (atomRight ⟨5073,by decide⟩) := by
  have hs : atomSpan ⟨5073,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5073,by decide⟩ = (⟨3631714883,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5073,by decide⟩ = (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5073_0_0j0
  · exact n5073_0_0j1
  · exact n5073_0_0j2
  · exact n5073_0_0j3
  · exact n5073_0_0j4
  · exact n5073_0_0j5
  · exact n5073_0_0j6
  · exact n5073_0_0j7
  · exact n5073_0_0j8
  · exact n5073_0_0j9
  · exact n5073_0_0j10
private theorem n5074_0_0j0 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5074_0_0v (by simp) n5074_0_0t0
private theorem n5074_0_0j1 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5074_0_0v (by simp) n5074_0_0t1
private theorem n5074_0_0j2 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5074_0_0v (by simp) n5074_0_0t2
private theorem n5074_0_0j3 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5074_0_0v (by simp) n5074_0_0t3
private theorem n5074_0_0j5 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5074_0_0v (by simp) n5074_0_0t5
private theorem n5074_0_0j6 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5074_0_0v (fun _ => activeSpan128) n5074_0_0t6
private theorem n5074_0_0j7 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5074_0_0v (by simp) n5074_0_0t7
private theorem n5074_0_0j8 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5074_0_0v (by simp) n5074_0_0t8
private theorem n5074_0_0j9 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5074_0_0v (by simp) n5074_0_0t9
private theorem n5074_0_0j4 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5074_valid endpointValue5075_valid endpointPass5074_4
private theorem n5074_0_0j10 : SpanFeatureComponent (atomOwner ⟨5074,by decide⟩) 128 (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) (⟨453976901,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5074_valid endpointValue5075_valid endpointPass5074_10
theorem atomReplay5074 : Numerics.SpanFeatureBounds (atomOwner ⟨5074,by decide⟩) (atomSpan ⟨5074,by decide⟩) (atomLeft ⟨5074,by decide⟩) (atomRight ⟨5074,by decide⟩) := by
  have hs : atomSpan ⟨5074,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5074,by decide⟩ = (⟨1076078519,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5074,by decide⟩ = (⟨453976901,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5074_0_0j0
  · exact n5074_0_0j1
  · exact n5074_0_0j2
  · exact n5074_0_0j3
  · exact n5074_0_0j4
  · exact n5074_0_0j5
  · exact n5074_0_0j6
  · exact n5074_0_0j7
  · exact n5074_0_0j8
  · exact n5074_0_0j9
  · exact n5074_0_0j10
private theorem n5075_0_0j0 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5075_0_0v (by simp) n5075_0_0t0
private theorem n5075_0_0j1 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5075_0_0v (by simp) n5075_0_0t1
private theorem n5075_0_0j2 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5075_0_0v (by simp) n5075_0_0t2
private theorem n5075_0_0j3 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5075_0_0v (by simp) n5075_0_0t3
private theorem n5075_0_0j5 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5075_0_0v (by simp) n5075_0_0t5
private theorem n5075_0_0j6 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5075_0_0v (fun _ => activeSpan128) n5075_0_0t6
private theorem n5075_0_0j7 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5075_0_0v (by simp) n5075_0_0t7
private theorem n5075_0_0j8 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5075_0_0v (by simp) n5075_0_0t8
private theorem n5075_0_0j9 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5075_0_0v (by simp) n5075_0_0t9
private theorem n5075_0_0j4 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5075_valid endpointValue5076_valid endpointPass5075_4
private theorem n5075_0_0j10 : SpanFeatureComponent (atomOwner ⟨5075,by decide⟩) 128 (⟨453976901,707788800,by decide,by decide⟩ : ℚ) (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5075_valid endpointValue5076_valid endpointPass5075_10
theorem atomReplay5075 : Numerics.SpanFeatureBounds (atomOwner ⟨5075,by decide⟩) (atomSpan ⟨5075,by decide⟩) (atomLeft ⟨5075,by decide⟩) (atomRight ⟨5075,by decide⟩) := by
  have hs : atomSpan ⟨5075,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5075,by decide⟩ = (⟨453976901,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5075,by decide⟩ = (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5075_0_0j0
  · exact n5075_0_0j1
  · exact n5075_0_0j2
  · exact n5075_0_0j3
  · exact n5075_0_0j4
  · exact n5075_0_0j5
  · exact n5075_0_0j6
  · exact n5075_0_0j7
  · exact n5075_0_0j8
  · exact n5075_0_0j9
  · exact n5075_0_0j10
private theorem n5076_0_0j0 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5076_0_0v (by simp) n5076_0_0t0
private theorem n5076_0_0j1 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5076_0_0v (by simp) n5076_0_0t1
private theorem n5076_0_0j2 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5076_0_0v (by simp) n5076_0_0t2
private theorem n5076_0_0j3 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5076_0_0v (by simp) n5076_0_0t3
private theorem n5076_0_0j5 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5076_0_0v (by simp) n5076_0_0t5
private theorem n5076_0_0j6 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5076_0_0v (fun _ => activeSpan128) n5076_0_0t6
private theorem n5076_0_0j7 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5076_0_0v (by simp) n5076_0_0t7
private theorem n5076_0_0j8 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5076_0_0v (by simp) n5076_0_0t8
private theorem n5076_0_0j9 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5076_0_0v (by simp) n5076_0_0t9
private theorem n5076_0_0j4 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5076_valid endpointValue5077_valid endpointPass5076_4
private theorem n5076_0_0j10 : SpanFeatureComponent (atomOwner ⟨5076,by decide⟩) 128 (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) (⟨134515403,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5076_valid endpointValue5077_valid endpointPass5076_10
theorem atomReplay5076 : Numerics.SpanFeatureBounds (atomOwner ⟨5076,by decide⟩) (atomSpan ⟨5076,by decide⟩) (atomLeft ⟨5076,by decide⟩) (atomRight ⟨5076,by decide⟩) := by
  have hs : atomSpan ⟨5076,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5076,by decide⟩ = (⟨29054924011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5076,by decide⟩ = (⟨134515403,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5076_0_0j0
  · exact n5076_0_0j1
  · exact n5076_0_0j2
  · exact n5076_0_0j3
  · exact n5076_0_0j4
  · exact n5076_0_0j5
  · exact n5076_0_0j6
  · exact n5076_0_0j7
  · exact n5076_0_0j8
  · exact n5076_0_0j9
  · exact n5076_0_0j10
private theorem n5077_0_0j0 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5077_0_0v (by simp) n5077_0_0t0
private theorem n5077_0_0j1 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5077_0_0v (by simp) n5077_0_0t1
private theorem n5077_0_0j2 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5077_0_0v (by simp) n5077_0_0t2
private theorem n5077_0_0j3 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5077_0_0v (by simp) n5077_0_0t3
private theorem n5077_0_0j5 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5077_0_0v (by simp) n5077_0_0t5
private theorem n5077_0_0j6 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5077_0_0v (fun _ => activeSpan128) n5077_0_0t6
private theorem n5077_0_0j7 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5077_0_0v (by simp) n5077_0_0t7
private theorem n5077_0_0j8 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5077_0_0v (by simp) n5077_0_0t8
private theorem n5077_0_0j9 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5077_0_0v (by simp) n5077_0_0t9
private theorem n5077_0_0j4 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5077_valid endpointValue5078_valid endpointPass5077_4
private theorem n5077_0_0j10 : SpanFeatureComponent (atomOwner ⟨5077,by decide⟩) 128 (⟨134515403,209715200,by decide,by decide⟩ : ℚ) (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5077_valid endpointValue5078_valid endpointPass5077_10
theorem atomReplay5077 : Numerics.SpanFeatureBounds (atomOwner ⟨5077,by decide⟩) (atomSpan ⟨5077,by decide⟩) (atomLeft ⟨5077,by decide⟩) (atomRight ⟨5077,by decide⟩) := by
  have hs : atomSpan ⟨5077,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5077,by decide⟩ = (⟨134515403,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5077,by decide⟩ = (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5077_0_0j0
  · exact n5077_0_0j1
  · exact n5077_0_0j2
  · exact n5077_0_0j3
  · exact n5077_0_0j4
  · exact n5077_0_0j5
  · exact n5077_0_0j6
  · exact n5077_0_0j7
  · exact n5077_0_0j8
  · exact n5077_0_0j9
  · exact n5077_0_0j10
private theorem n5078_0_0j0 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5078_0_0v (by simp) n5078_0_0t0
private theorem n5078_0_0j1 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5078_0_0v (by simp) n5078_0_0t1
private theorem n5078_0_0j2 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5078_0_0v (by simp) n5078_0_0t2
private theorem n5078_0_0j3 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5078_0_0v (by simp) n5078_0_0t3
private theorem n5078_0_0j5 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5078_0_0v (by simp) n5078_0_0t5
private theorem n5078_0_0j6 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5078_0_0v (fun _ => activeSpan128) n5078_0_0t6
private theorem n5078_0_0j7 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5078_0_0v (by simp) n5078_0_0t7
private theorem n5078_0_0j8 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5078_0_0v (by simp) n5078_0_0t8
private theorem n5078_0_0j9 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5078_0_0v (by simp) n5078_0_0t9
private theorem n5078_0_0j4 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5078_valid endpointValue5079_valid endpointPass5078_4
private theorem n5078_0_0j10 : SpanFeatureComponent (atomOwner ⟨5078,by decide⟩) 128 (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) (⟨7093783,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5078_valid endpointValue5079_valid endpointPass5078_10
theorem atomReplay5078 : Numerics.SpanFeatureBounds (atomOwner ⟨5078,by decide⟩) (atomSpan ⟨5078,by decide⟩) (atomLeft ⟨5078,by decide⟩) (atomRight ⟨5078,by decide⟩) := by
  have hs : atomSpan ⟨5078,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5078,by decide⟩ = (⟨29055730769,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5078,by decide⟩ = (⟨7093783,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5078_0_0j0
  · exact n5078_0_0j1
  · exact n5078_0_0j2
  · exact n5078_0_0j3
  · exact n5078_0_0j4
  · exact n5078_0_0j5
  · exact n5078_0_0j6
  · exact n5078_0_0j7
  · exact n5078_0_0j8
  · exact n5078_0_0j9
  · exact n5078_0_0j10
private theorem n5079_0_0j0 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5079_0_0v (by simp) n5079_0_0t0
private theorem n5079_0_0j1 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5079_0_0v (by simp) n5079_0_0t1
private theorem n5079_0_0j2 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5079_0_0v (by simp) n5079_0_0t2
private theorem n5079_0_0j3 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5079_0_0v (by simp) n5079_0_0t3
private theorem n5079_0_0j5 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5079_0_0v (by simp) n5079_0_0t5
private theorem n5079_0_0j6 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5079_0_0v (fun _ => activeSpan128) n5079_0_0t6
private theorem n5079_0_0j7 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5079_0_0v (by simp) n5079_0_0t7
private theorem n5079_0_0j8 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5079_0_0v (by simp) n5079_0_0t8
private theorem n5079_0_0j9 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5079_0_0v (by simp) n5079_0_0t9
private theorem n5079_0_0j4 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5079_valid endpointValue5080_valid endpointPass5079_4
private theorem n5079_0_0j10 : SpanFeatureComponent (atomOwner ⟨5079,by decide⟩) 128 (⟨7093783,11059200,by decide,by decide⟩ : ℚ) (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5079_valid endpointValue5080_valid endpointPass5079_10
theorem atomReplay5079 : Numerics.SpanFeatureBounds (atomOwner ⟨5079,by decide⟩) (atomSpan ⟨5079,by decide⟩) (atomLeft ⟨5079,by decide⟩) (atomRight ⟨5079,by decide⟩) := by
  have hs : atomSpan ⟨5079,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5079,by decide⟩ = (⟨7093783,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5079,by decide⟩ = (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5079_0_0j0
  · exact n5079_0_0j1
  · exact n5079_0_0j2
  · exact n5079_0_0j3
  · exact n5079_0_0j4
  · exact n5079_0_0j5
  · exact n5079_0_0j6
  · exact n5079_0_0j7
  · exact n5079_0_0j8
  · exact n5079_0_0j9
  · exact n5079_0_0j10
private theorem n5080_0_0j0 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5080_0_0v (by simp) n5080_0_0t0
private theorem n5080_0_0j1 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5080_0_0v (by simp) n5080_0_0t1
private theorem n5080_0_0j2 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5080_0_0v (by simp) n5080_0_0t2
private theorem n5080_0_0j3 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5080_0_0v (by simp) n5080_0_0t3
private theorem n5080_0_0j5 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5080_0_0v (by simp) n5080_0_0t5
private theorem n5080_0_0j6 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5080_0_0v (fun _ => activeSpan128) n5080_0_0t6
private theorem n5080_0_0j7 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5080_0_0v (by simp) n5080_0_0t7
private theorem n5080_0_0j8 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5080_0_0v (by simp) n5080_0_0t8
private theorem n5080_0_0j9 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5080_0_0v (by simp) n5080_0_0t9
private theorem n5080_0_0j4 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5080_valid endpointValue5081_valid endpointPass5080_4
private theorem n5080_0_0j10 : SpanFeatureComponent (atomOwner ⟨5080,by decide⟩) 128 (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5080_valid endpointValue5081_valid endpointPass5080_10
theorem atomReplay5080 : Numerics.SpanFeatureBounds (atomOwner ⟨5080,by decide⟩) (atomSpan ⟨5080,by decide⟩) (atomLeft ⟨5080,by decide⟩) (atomRight ⟨5080,by decide⟩) := by
  have hs : atomSpan ⟨5080,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5080,by decide⟩ = (⟨1076168157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5080,by decide⟩ = (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5080_0_0j0
  · exact n5080_0_0j1
  · exact n5080_0_0j2
  · exact n5080_0_0j3
  · exact n5080_0_0j4
  · exact n5080_0_0j5
  · exact n5080_0_0j6
  · exact n5080_0_0j7
  · exact n5080_0_0j8
  · exact n5080_0_0j9
  · exact n5080_0_0j10
private theorem n5081_0_0j0 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5081_0_0v (by simp) n5081_0_0t0
private theorem n5081_0_0j1 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5081_0_0v (by simp) n5081_0_0t1
private theorem n5081_0_0j2 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5081_0_0v (by simp) n5081_0_0t2
private theorem n5081_0_0j3 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5081_0_0v (by simp) n5081_0_0t3
private theorem n5081_0_0j5 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5081_0_0v (by simp) n5081_0_0t5
private theorem n5081_0_0j6 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5081_0_0v (fun _ => activeSpan128) n5081_0_0t6
private theorem n5081_0_0j7 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5081_0_0v (by simp) n5081_0_0t7
private theorem n5081_0_0j8 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5081_0_0v (by simp) n5081_0_0t8
private theorem n5081_0_0j9 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5081_0_0v (by simp) n5081_0_0t9
private theorem n5081_0_0j4 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5081_valid endpointValue5082_valid endpointPass5081_4
private theorem n5081_0_0j10 : SpanFeatureComponent (atomOwner ⟨5081,by decide⟩) 128 (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5081_valid endpointValue5082_valid endpointPass5081_10
theorem atomReplay5081 : Numerics.SpanFeatureBounds (atomOwner ⟨5081,by decide⟩) (atomSpan ⟨5081,by decide⟩) (atomLeft ⟨5081,by decide⟩) (atomRight ⟨5081,by decide⟩) := by
  have hs : atomSpan ⟨5081,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5081,by decide⟩ = (⟨3632118247,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5081,by decide⟩ = (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5081_0_0j0
  · exact n5081_0_0j1
  · exact n5081_0_0j2
  · exact n5081_0_0j3
  · exact n5081_0_0j4
  · exact n5081_0_0j5
  · exact n5081_0_0j6
  · exact n5081_0_0j7
  · exact n5081_0_0j8
  · exact n5081_0_0j9
  · exact n5081_0_0j10
private theorem n5082_0_0j0 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5082_0_0v (by simp) n5082_0_0t0
private theorem n5082_0_0j1 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5082_0_0v (by simp) n5082_0_0t1
private theorem n5082_0_0j2 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5082_0_0v (by simp) n5082_0_0t2
private theorem n5082_0_0j3 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5082_0_0v (by simp) n5082_0_0t3
private theorem n5082_0_0j5 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5082_0_0v (by simp) n5082_0_0t5
private theorem n5082_0_0j6 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5082_0_0v (fun _ => activeSpan128) n5082_0_0t6
private theorem n5082_0_0j7 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5082_0_0v (by simp) n5082_0_0t7
private theorem n5082_0_0j8 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5082_0_0v (by simp) n5082_0_0t8
private theorem n5082_0_0j9 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5082_0_0v (by simp) n5082_0_0t9
private theorem n5082_0_0j4 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5082_valid endpointValue5083_valid endpointPass5082_4
private theorem n5082_0_0j10 : SpanFeatureComponent (atomOwner ⟨5082,by decide⟩) 128 (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) (⟨16815833,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5082_valid endpointValue5083_valid endpointPass5082_10
theorem atomReplay5082 : Numerics.SpanFeatureBounds (atomOwner ⟨5082,by decide⟩) (atomSpan ⟨5082,by decide⟩) (atomLeft ⟨5082,by decide⟩) (atomRight ⟨5082,by decide⟩) := by
  have hs : atomSpan ⟨5082,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5082,by decide⟩ = (⟨29057352373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5082,by decide⟩ = (⟨16815833,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5082_0_0j0
  · exact n5082_0_0j1
  · exact n5082_0_0j2
  · exact n5082_0_0j3
  · exact n5082_0_0j4
  · exact n5082_0_0j5
  · exact n5082_0_0j6
  · exact n5082_0_0j7
  · exact n5082_0_0j8
  · exact n5082_0_0j9
  · exact n5082_0_0j10
private theorem n5083_0_0j0 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5083_0_0v (by simp) n5083_0_0t0
private theorem n5083_0_0j1 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5083_0_0v (by simp) n5083_0_0t1
private theorem n5083_0_0j2 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5083_0_0v (by simp) n5083_0_0t2
private theorem n5083_0_0j3 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5083_0_0v (by simp) n5083_0_0t3
private theorem n5083_0_0j5 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5083_0_0v (by simp) n5083_0_0t5
private theorem n5083_0_0j6 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5083_0_0v (fun _ => activeSpan128) n5083_0_0t6
private theorem n5083_0_0j7 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5083_0_0v (by simp) n5083_0_0t7
private theorem n5083_0_0j8 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5083_0_0v (by simp) n5083_0_0t8
private theorem n5083_0_0j9 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5083_0_0v (by simp) n5083_0_0t9
private theorem n5083_0_0j4 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5083_valid endpointValue5084_valid endpointPass5083_4
private theorem n5083_0_0j10 : SpanFeatureComponent (atomOwner ⟨5083,by decide⟩) 128 (⟨16815833,26214400,by decide,by decide⟩ : ℚ) (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5083_valid endpointValue5084_valid endpointPass5083_10
theorem atomReplay5083 : Numerics.SpanFeatureBounds (atomOwner ⟨5083,by decide⟩) (atomSpan ⟨5083,by decide⟩) (atomLeft ⟨5083,by decide⟩) (atomRight ⟨5083,by decide⟩) := by
  have hs : atomSpan ⟨5083,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5083,by decide⟩ = (⟨16815833,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5083,by decide⟩ = (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5083_0_0j0
  · exact n5083_0_0j1
  · exact n5083_0_0j2
  · exact n5083_0_0j3
  · exact n5083_0_0j4
  · exact n5083_0_0j5
  · exact n5083_0_0j6
  · exact n5083_0_0j7
  · exact n5083_0_0j8
  · exact n5083_0_0j9
  · exact n5083_0_0j10
private theorem n5084_0_0j0 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5084_0_0v (by simp) n5084_0_0t0
private theorem n5084_0_0j1 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5084_0_0v (by simp) n5084_0_0t1
private theorem n5084_0_0j2 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5084_0_0v (by simp) n5084_0_0t2
private theorem n5084_0_0j3 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5084_0_0v (by simp) n5084_0_0t3
private theorem n5084_0_0j5 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5084_0_0v (by simp) n5084_0_0t5
private theorem n5084_0_0j6 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5084_0_0v (fun _ => activeSpan128) n5084_0_0t6
private theorem n5084_0_0j7 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5084_0_0v (by simp) n5084_0_0t7
private theorem n5084_0_0j8 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5084_0_0v (by simp) n5084_0_0t8
private theorem n5084_0_0j9 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5084_0_0v (by simp) n5084_0_0t9
private theorem n5084_0_0j4 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5084_valid endpointValue5085_valid endpointPass5084_4
private theorem n5084_0_0j10 : SpanFeatureComponent (atomOwner ⟨5084,by decide⟩) 128 (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5084_valid endpointValue5085_valid endpointPass5084_10
theorem atomReplay5084 : Numerics.SpanFeatureBounds (atomOwner ⟨5084,by decide⟩) (atomSpan ⟨5084,by decide⟩) (atomLeft ⟨5084,by decide⟩) (atomRight ⟨5084,by decide⟩) := by
  have hs : atomSpan ⟨5084,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5084,by decide⟩ = (⟨29058167123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5084,by decide⟩ = (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5084_0_0j0
  · exact n5084_0_0j1
  · exact n5084_0_0j2
  · exact n5084_0_0j3
  · exact n5084_0_0j4
  · exact n5084_0_0j5
  · exact n5084_0_0j6
  · exact n5084_0_0j7
  · exact n5084_0_0j8
  · exact n5084_0_0j9
  · exact n5084_0_0j10
private theorem n5085_0_0j0 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5085_0_0v (by simp) n5085_0_0t0
private theorem n5085_0_0j1 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5085_0_0v (by simp) n5085_0_0t1
private theorem n5085_0_0j2 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5085_0_0v (by simp) n5085_0_0t2
private theorem n5085_0_0j3 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5085_0_0v (by simp) n5085_0_0t3
private theorem n5085_0_0j5 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5085_0_0v (by simp) n5085_0_0t5
private theorem n5085_0_0j6 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5085_0_0v (fun _ => activeSpan128) n5085_0_0t6
private theorem n5085_0_0j7 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5085_0_0v (by simp) n5085_0_0t7
private theorem n5085_0_0j8 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5085_0_0v (by simp) n5085_0_0t8
private theorem n5085_0_0j9 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5085_0_0v (by simp) n5085_0_0t9
private theorem n5085_0_0j4 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5085_valid endpointValue5086_valid endpointPass5085_4
private theorem n5085_0_0j10 : SpanFeatureComponent (atomOwner ⟨5085,by decide⟩) 128 (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5085_valid endpointValue5086_valid endpointPass5085_10
theorem atomReplay5085 : Numerics.SpanFeatureBounds (atomOwner ⟨5085,by decide⟩) (atomSpan ⟨5085,by decide⟩) (atomLeft ⟨5085,by decide⟩) (atomRight ⟨5085,by decide⟩) := by
  have hs : atomSpan ⟨5085,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5085,by decide⟩ = (⟨3632321933,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5085,by decide⟩ = (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5085_0_0j0
  · exact n5085_0_0j1
  · exact n5085_0_0j2
  · exact n5085_0_0j3
  · exact n5085_0_0j4
  · exact n5085_0_0j5
  · exact n5085_0_0j6
  · exact n5085_0_0j7
  · exact n5085_0_0j8
  · exact n5085_0_0j9
  · exact n5085_0_0j10
private theorem n5086_0_0j0 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5086_0_0v (by simp) n5086_0_0t0
private theorem n5086_0_0j1 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5086_0_0v (by simp) n5086_0_0t1
private theorem n5086_0_0j2 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5086_0_0v (by simp) n5086_0_0t2
private theorem n5086_0_0j3 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5086_0_0v (by simp) n5086_0_0t3
private theorem n5086_0_0j5 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5086_0_0v (by simp) n5086_0_0t5
private theorem n5086_0_0j6 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5086_0_0v (fun _ => activeSpan128) n5086_0_0t6
private theorem n5086_0_0j7 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5086_0_0v (by simp) n5086_0_0t7
private theorem n5086_0_0j8 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5086_0_0v (by simp) n5086_0_0t8
private theorem n5086_0_0j9 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5086_0_0v (by simp) n5086_0_0t9
private theorem n5086_0_0j4 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5086_valid endpointValue5087_valid endpointPass5086_4
private theorem n5086_0_0j10 : SpanFeatureComponent (atomOwner ⟨5086,by decide⟩) 128 (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) (⟨56756629,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5086_valid endpointValue5087_valid endpointPass5086_10
theorem atomReplay5086 : Numerics.SpanFeatureBounds (atomOwner ⟨5086,by decide⟩) (atomSpan ⟨5086,by decide⟩) (atomLeft ⟨5086,by decide⟩) (atomRight ⟨5086,by decide⟩) := by
  have hs : atomSpan ⟨5086,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5086,by decide⟩ = (⟨1076258683,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5086,by decide⟩ = (⟨56756629,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5086_0_0j0
  · exact n5086_0_0j1
  · exact n5086_0_0j2
  · exact n5086_0_0j3
  · exact n5086_0_0j4
  · exact n5086_0_0j5
  · exact n5086_0_0j6
  · exact n5086_0_0j7
  · exact n5086_0_0j8
  · exact n5086_0_0j9
  · exact n5086_0_0j10
private theorem n5087_0_0j0 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5087_0_0v (by simp) n5087_0_0t0
private theorem n5087_0_0j1 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5087_0_0v (by simp) n5087_0_0t1
private theorem n5087_0_0j2 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5087_0_0v (by simp) n5087_0_0t2
private theorem n5087_0_0j3 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5087_0_0v (by simp) n5087_0_0t3
private theorem n5087_0_0j5 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5087_0_0v (by simp) n5087_0_0t5
private theorem n5087_0_0j6 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5087_0_0v (fun _ => activeSpan128) n5087_0_0t6
private theorem n5087_0_0j7 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5087_0_0v (by simp) n5087_0_0t7
private theorem n5087_0_0j8 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5087_0_0v (by simp) n5087_0_0t8
private theorem n5087_0_0j9 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5087_0_0v (by simp) n5087_0_0t9
private theorem n5087_0_0j4 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5087_valid endpointValue5088_valid endpointPass5087_4
private theorem n5087_0_0j10 : SpanFeatureComponent (atomOwner ⟨5087,by decide⟩) 128 (⟨56756629,88473600,by decide,by decide⟩ : ℚ) (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5087_valid endpointValue5088_valid endpointPass5087_10
theorem atomReplay5087 : Numerics.SpanFeatureBounds (atomOwner ⟨5087,by decide⟩) (atomSpan ⟨5087,by decide⟩) (atomLeft ⟨5087,by decide⟩) (atomRight ⟨5087,by decide⟩) := by
  have hs : atomSpan ⟨5087,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5087,by decide⟩ = (⟨56756629,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5087,by decide⟩ = (⟨29059804279,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5087_0_0j0
  · exact n5087_0_0j1
  · exact n5087_0_0j2
  · exact n5087_0_0j3
  · exact n5087_0_0j4
  · exact n5087_0_0j5
  · exact n5087_0_0j6
  · exact n5087_0_0j7
  · exact n5087_0_0j8
  · exact n5087_0_0j9
  · exact n5087_0_0j10

theorem replayPart158 : CoversIndices AtomReplayed 5056 5088 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5056 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5056
  · intro h
    exact atomReplay5057
  · intro h
    exact atomReplay5058
  · intro h
    exact atomReplay5059
  · intro h
    exact atomReplay5060
  · intro h
    exact atomReplay5061
  · intro h
    exact atomReplay5062
  · intro h
    exact atomReplay5063
  · intro h
    exact atomReplay5064
  · intro h
    exact atomReplay5065
  · intro h
    exact atomReplay5066
  · intro h
    exact atomReplay5067
  · intro h
    exact atomReplay5068
  · intro h
    exact atomReplay5069
  · intro h
    exact atomReplay5070
  · intro h
    exact atomReplay5071
  · intro h
    exact atomReplay5072
  · intro h
    exact atomReplay5073
  · intro h
    exact atomReplay5074
  · intro h
    exact atomReplay5075
  · intro h
    exact atomReplay5076
  · intro h
    exact atomReplay5077
  · intro h
    exact atomReplay5078
  · intro h
    exact atomReplay5079
  · intro h
    exact atomReplay5080
  · intro h
    exact atomReplay5081
  · intro h
    exact atomReplay5082
  · intro h
    exact atomReplay5083
  · intro h
    exact atomReplay5084
  · intro h
    exact atomReplay5085
  · intro h
    exact atomReplay5086
  · intro h
    exact atomReplay5087
end Frankl.CertificateFeature
