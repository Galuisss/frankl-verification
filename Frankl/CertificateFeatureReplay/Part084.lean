import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part084
import Frankl.CertificateFeatureReplay.Part082
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2688_0_0j0 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2688_0_0v (by simp) n2688_0_0t0
private theorem n2688_0_0j1 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2688_0_0v (by simp) n2688_0_0t1
private theorem n2688_0_0j2 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2688_0_0v (by simp) n2688_0_0t2
private theorem n2688_0_0j3 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2688_0_0v (by simp) n2688_0_0t3
private theorem n2688_0_0j5 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2688_0_0v (by simp) n2688_0_0t5
private theorem n2688_0_0j6 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2688_0_0v (fun _ => activeSpan124) n2688_0_0t6
private theorem n2688_0_0j7 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2688_0_0v (by simp) n2688_0_0t7
private theorem n2688_0_0j8 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2688_0_0v (by simp) n2688_0_0t8
private theorem n2688_0_0j9 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2688_0_0v (by simp) n2688_0_0t9
private theorem n2688_0_0j4 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2688_valid endpointValue2689_valid endpointPass2688_4
private theorem n2688_0_0j10 : SpanFeatureComponent (atomOwner ⟨2688,by decide⟩) 124 (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2688_valid endpointValue2689_valid endpointPass2688_10
theorem atomReplay2688 : Numerics.SpanFeatureBounds (atomOwner ⟨2688,by decide⟩) (atomSpan ⟨2688,by decide⟩) (atomLeft ⟨2688,by decide⟩) (atomRight ⟨2688,by decide⟩) := by
  have hs : atomSpan ⟨2688,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2688,by decide⟩ = (⟨705200681,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2688,by decide⟩ = (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2688_0_0j0
  · exact n2688_0_0j1
  · exact n2688_0_0j2
  · exact n2688_0_0j3
  · exact n2688_0_0j4
  · exact n2688_0_0j5
  · exact n2688_0_0j6
  · exact n2688_0_0j7
  · exact n2688_0_0j8
  · exact n2688_0_0j9
  · exact n2688_0_0j10
private theorem n2689_0_0j0 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2689_0_0v (by simp) n2689_0_0t0
private theorem n2689_0_0j1 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2689_0_0v (by simp) n2689_0_0t1
private theorem n2689_0_0j2 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2689_0_0v (by simp) n2689_0_0t2
private theorem n2689_0_0j3 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2689_0_0v (by simp) n2689_0_0t3
private theorem n2689_0_0j5 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2689_0_0v (by simp) n2689_0_0t5
private theorem n2689_0_0j6 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2689_0_0v (fun _ => activeSpan124) n2689_0_0t6
private theorem n2689_0_0j7 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2689_0_0v (by simp) n2689_0_0t7
private theorem n2689_0_0j8 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2689_0_0v (by simp) n2689_0_0t8
private theorem n2689_0_0j9 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2689_0_0v (by simp) n2689_0_0t9
private theorem n2689_0_0j4 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2689_valid endpointValue2690_valid endpointPass2689_4
private theorem n2689_0_0j10 : SpanFeatureComponent (atomOwner ⟨2689,by decide⟩) 124 (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) (⟨81623,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2689_valid endpointValue2690_valid endpointPass2689_10
theorem atomReplay2689 : Numerics.SpanFeatureBounds (atomOwner ⟨2689,by decide⟩) (atomSpan ⟨2689,by decide⟩) (atomLeft ⟨2689,by decide⟩) (atomRight ⟨2689,by decide⟩) := by
  have hs : atomSpan ⟨2689,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2689,by decide⟩ = (⟨28208468089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2689,by decide⟩ = (⟨81623,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2689_0_0j0
  · exact n2689_0_0j1
  · exact n2689_0_0j2
  · exact n2689_0_0j3
  · exact n2689_0_0j4
  · exact n2689_0_0j5
  · exact n2689_0_0j6
  · exact n2689_0_0j7
  · exact n2689_0_0j8
  · exact n2689_0_0j9
  · exact n2689_0_0j10
private theorem n2690_0_0j0 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2690_0_0v (by simp) n2690_0_0t0
private theorem n2690_0_0j1 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2690_0_0v (by simp) n2690_0_0t1
private theorem n2690_0_0j2 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2690_0_0v (by simp) n2690_0_0t2
private theorem n2690_0_0j3 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2690_0_0v (by simp) n2690_0_0t3
private theorem n2690_0_0j5 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2690_0_0v (by simp) n2690_0_0t5
private theorem n2690_0_0j6 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2690_0_0v (fun _ => activeSpan124) n2690_0_0t6
private theorem n2690_0_0j7 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2690_0_0v (by simp) n2690_0_0t7
private theorem n2690_0_0j8 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2690_0_0v (by simp) n2690_0_0t8
private theorem n2690_0_0j9 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2690_0_0v (by simp) n2690_0_0t9
private theorem n2690_0_0j4 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2690_valid endpointValue2691_valid endpointPass2690_4
private theorem n2690_0_0j10 : SpanFeatureComponent (atomOwner ⟨2690,by decide⟩) 124 (⟨81623,131072,by decide,by decide⟩ : ℚ) (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2690_valid endpointValue2691_valid endpointPass2690_10
theorem atomReplay2690 : Numerics.SpanFeatureBounds (atomOwner ⟨2690,by decide⟩) (atomSpan ⟨2690,by decide⟩) (atomLeft ⟨2690,by decide⟩) (atomRight ⟨2690,by decide⟩) := by
  have hs : atomSpan ⟨2690,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2690,by decide⟩ = (⟨81623,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2690,by decide⟩ = (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2690_0_0j0
  · exact n2690_0_0j1
  · exact n2690_0_0j2
  · exact n2690_0_0j3
  · exact n2690_0_0j4
  · exact n2690_0_0j5
  · exact n2690_0_0j6
  · exact n2690_0_0j7
  · exact n2690_0_0j8
  · exact n2690_0_0j9
  · exact n2690_0_0j10
private theorem n2691_0_0j0 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2691_0_0v (by simp) n2691_0_0t0
private theorem n2691_0_0j1 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2691_0_0v (by simp) n2691_0_0t1
private theorem n2691_0_0j2 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2691_0_0v (by simp) n2691_0_0t2
private theorem n2691_0_0j3 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2691_0_0v (by simp) n2691_0_0t3
private theorem n2691_0_0j5 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2691_0_0v (by simp) n2691_0_0t5
private theorem n2691_0_0j6 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2691_0_0v (fun _ => activeSpan124) n2691_0_0t6
private theorem n2691_0_0j7 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2691_0_0v (by simp) n2691_0_0t7
private theorem n2691_0_0j8 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2691_0_0v (by simp) n2691_0_0t8
private theorem n2691_0_0j9 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2691_0_0v (by simp) n2691_0_0t9
private theorem n2691_0_0j4 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2691_valid endpointValue2692_valid endpointPass2691_4
private theorem n2691_0_0j10 : SpanFeatureComponent (atomOwner ⟨2691,by decide⟩) 124 (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2691_valid endpointValue2692_valid endpointPass2691_10
theorem atomReplay2691 : Numerics.SpanFeatureBounds (atomOwner ⟨2691,by decide⟩) (atomSpan ⟨2691,by decide⟩) (atomLeft ⟨2691,by decide⟩) (atomRight ⟨2691,by decide⟩) := by
  have hs : atomSpan ⟨2691,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2691,by decide⟩ = (⟨28209349367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2691,by decide⟩ = (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2691_0_0j0
  · exact n2691_0_0j1
  · exact n2691_0_0j2
  · exact n2691_0_0j3
  · exact n2691_0_0j4
  · exact n2691_0_0j5
  · exact n2691_0_0j6
  · exact n2691_0_0j7
  · exact n2691_0_0j8
  · exact n2691_0_0j9
  · exact n2691_0_0j10
private theorem n2692_0_0j0 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2692_0_0v (by simp) n2692_0_0t0
private theorem n2692_0_0j1 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2692_0_0v (by simp) n2692_0_0t1
private theorem n2692_0_0j2 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2692_0_0v (by simp) n2692_0_0t2
private theorem n2692_0_0j3 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2692_0_0v (by simp) n2692_0_0t3
private theorem n2692_0_0j5 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2692_0_0v (by simp) n2692_0_0t5
private theorem n2692_0_0j6 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2692_0_0v (fun _ => activeSpan124) n2692_0_0t6
private theorem n2692_0_0j7 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2692_0_0v (by simp) n2692_0_0t7
private theorem n2692_0_0j8 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2692_0_0v (by simp) n2692_0_0t8
private theorem n2692_0_0j9 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2692_0_0v (by simp) n2692_0_0t9
private theorem n2692_0_0j4 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2692_valid endpointValue2693_valid endpointPass2692_4
private theorem n2692_0_0j10 : SpanFeatureComponent (atomOwner ⟨2692,by decide⟩) 124 (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) (⟨208964667,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2692_valid endpointValue2693_valid endpointPass2692_10
theorem atomReplay2692 : Numerics.SpanFeatureBounds (atomOwner ⟨2692,by decide⟩) (atomSpan ⟨2692,by decide⟩) (atomLeft ⟨2692,by decide⟩) (atomRight ⟨2692,by decide⟩) := by
  have hs : atomSpan ⟨2692,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2692,by decide⟩ = (⟨3526223723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2692,by decide⟩ = (⟨208964667,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2692_0_0j0
  · exact n2692_0_0j1
  · exact n2692_0_0j2
  · exact n2692_0_0j3
  · exact n2692_0_0j4
  · exact n2692_0_0j5
  · exact n2692_0_0j6
  · exact n2692_0_0j7
  · exact n2692_0_0j8
  · exact n2692_0_0j9
  · exact n2692_0_0j10
private theorem n2693_0_0j0 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2693_0_0v (by simp) n2693_0_0t0
private theorem n2693_0_0j1 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2693_0_0v (by simp) n2693_0_0t1
private theorem n2693_0_0j2 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2693_0_0v (by simp) n2693_0_0t2
private theorem n2693_0_0j3 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2693_0_0v (by simp) n2693_0_0t3
private theorem n2693_0_0j5 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2693_0_0v (by simp) n2693_0_0t5
private theorem n2693_0_0j6 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2693_0_0v (fun _ => activeSpan124) n2693_0_0t6
private theorem n2693_0_0j7 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2693_0_0v (by simp) n2693_0_0t7
private theorem n2693_0_0j8 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2693_0_0v (by simp) n2693_0_0t8
private theorem n2693_0_0j9 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2693_0_0v (by simp) n2693_0_0t9
private theorem n2693_0_0j4 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2693_valid endpointValue2694_valid endpointPass2693_4
private theorem n2693_0_0j10 : SpanFeatureComponent (atomOwner ⟨2693,by decide⟩) 124 (⟨208964667,335544320,by decide,by decide⟩ : ℚ) (⟨440791721,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2693_valid endpointValue2694_valid endpointPass2693_10
theorem atomReplay2693 : Numerics.SpanFeatureBounds (atomOwner ⟨2693,by decide⟩) (atomSpan ⟨2693,by decide⟩) (atomLeft ⟨2693,by decide⟩) (atomRight ⟨2693,by decide⟩) := by
  have hs : atomSpan ⟨2693,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2693,by decide⟩ = (⟨208964667,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2693,by decide⟩ = (⟨440791721,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2693_0_0j0
  · exact n2693_0_0j1
  · exact n2693_0_0j2
  · exact n2693_0_0j3
  · exact n2693_0_0j4
  · exact n2693_0_0j5
  · exact n2693_0_0j6
  · exact n2693_0_0j7
  · exact n2693_0_0j8
  · exact n2693_0_0j9
  · exact n2693_0_0j10
private theorem n2694_0_0j0 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2694_0_0v (by simp) n2694_0_0t0
private theorem n2694_0_0j1 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2694_0_0v (by simp) n2694_0_0t1
private theorem n2694_0_0j2 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2694_0_0v (by simp) n2694_0_0t2
private theorem n2694_0_0j3 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2694_0_0v (by simp) n2694_0_0t3
private theorem n2694_0_0j5 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2694_0_0v (by simp) n2694_0_0t5
private theorem n2694_0_0j6 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2694_0_0v (fun _ => activeSpan124) n2694_0_0t6
private theorem n2694_0_0j7 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2694_0_0v (by simp) n2694_0_0t7
private theorem n2694_0_0j8 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2694_0_0v (by simp) n2694_0_0t8
private theorem n2694_0_0j9 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2694_0_0v (by simp) n2694_0_0t9
private theorem n2694_0_0j4 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2694_valid endpointValue2695_valid endpointPass2694_4
private theorem n2694_0_0j10 : SpanFeatureComponent (atomOwner ⟨2694,by decide⟩) 124 (⟨440791721,707788800,by decide,by decide⟩ : ℚ) (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2694_valid endpointValue2695_valid endpointPass2694_10
theorem atomReplay2694 : Numerics.SpanFeatureBounds (atomOwner ⟨2694,by decide⟩) (atomSpan ⟨2694,by decide⟩) (atomLeft ⟨2694,by decide⟩) (atomRight ⟨2694,by decide⟩) := by
  have hs : atomSpan ⟨2694,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2694,by decide⟩ = (⟨440791721,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2694,by decide⟩ = (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2694_0_0j0
  · exact n2694_0_0j1
  · exact n2694_0_0j2
  · exact n2694_0_0j3
  · exact n2694_0_0j4
  · exact n2694_0_0j5
  · exact n2694_0_0j6
  · exact n2694_0_0j7
  · exact n2694_0_0j8
  · exact n2694_0_0j9
  · exact n2694_0_0j10
private theorem n2695_0_0j0 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2695_0_0v (by simp) n2695_0_0t0
private theorem n2695_0_0j1 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2695_0_0v (by simp) n2695_0_0t1
private theorem n2695_0_0j2 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2695_0_0v (by simp) n2695_0_0t2
private theorem n2695_0_0j3 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2695_0_0v (by simp) n2695_0_0t3
private theorem n2695_0_0j5 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2695_0_0v (by simp) n2695_0_0t5
private theorem n2695_0_0j6 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2695_0_0v (fun _ => activeSpan124) n2695_0_0t6
private theorem n2695_0_0j7 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2695_0_0v (by simp) n2695_0_0t7
private theorem n2695_0_0j8 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2695_0_0v (by simp) n2695_0_0t8
private theorem n2695_0_0j9 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2695_0_0v (by simp) n2695_0_0t9
private theorem n2695_0_0j4 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2695_valid endpointValue2696_valid endpointPass2695_4
private theorem n2695_0_0j10 : SpanFeatureComponent (atomOwner ⟨2695,by decide⟩) 124 (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) (⟨130609027,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2695_valid endpointValue2696_valid endpointPass2695_10
theorem atomReplay2695 : Numerics.SpanFeatureBounds (atomOwner ⟨2695,by decide⟩) (atomSpan ⟨2695,by decide⟩) (atomLeft ⟨2695,by decide⟩) (atomRight ⟨2695,by decide⟩) := by
  have hs : atomSpan ⟨2695,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2695,by decide⟩ = (⟨1128444403,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2695,by decide⟩ = (⟨130609027,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2695_0_0j0
  · exact n2695_0_0j1
  · exact n2695_0_0j2
  · exact n2695_0_0j3
  · exact n2695_0_0j4
  · exact n2695_0_0j5
  · exact n2695_0_0j6
  · exact n2695_0_0j7
  · exact n2695_0_0j8
  · exact n2695_0_0j9
  · exact n2695_0_0j10
private theorem n2696_0_0j0 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2696_0_0v (by simp) n2696_0_0t0
private theorem n2696_0_0j1 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2696_0_0v (by simp) n2696_0_0t1
private theorem n2696_0_0j2 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2696_0_0v (by simp) n2696_0_0t2
private theorem n2696_0_0j3 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2696_0_0v (by simp) n2696_0_0t3
private theorem n2696_0_0j5 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2696_0_0v (by simp) n2696_0_0t5
private theorem n2696_0_0j6 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2696_0_0v (fun _ => activeSpan124) n2696_0_0t6
private theorem n2696_0_0j7 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2696_0_0v (by simp) n2696_0_0t7
private theorem n2696_0_0j8 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2696_0_0v (by simp) n2696_0_0t8
private theorem n2696_0_0j9 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2696_0_0v (by simp) n2696_0_0t9
private theorem n2696_0_0j4 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2696_valid endpointValue2697_valid endpointPass2696_4
private theorem n2696_0_0j10 : SpanFeatureComponent (atomOwner ⟨2696,by decide⟩) 124 (⟨130609027,209715200,by decide,by decide⟩ : ℚ) (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2696_valid endpointValue2697_valid endpointPass2696_10
theorem atomReplay2696 : Numerics.SpanFeatureBounds (atomOwner ⟨2696,by decide⟩) (atomSpan ⟨2696,by decide⟩) (atomLeft ⟨2696,by decide⟩) (atomRight ⟨2696,by decide⟩) := by
  have hs : atomSpan ⟨2696,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2696,by decide⟩ = (⟨130609027,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2696,by decide⟩ = (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2696_0_0j0
  · exact n2696_0_0j1
  · exact n2696_0_0j2
  · exact n2696_0_0j3
  · exact n2696_0_0j4
  · exact n2696_0_0j5
  · exact n2696_0_0j6
  · exact n2696_0_0j7
  · exact n2696_0_0j8
  · exact n2696_0_0j9
  · exact n2696_0_0j10
private theorem n2697_0_0j0 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2697_0_0v (by simp) n2697_0_0t0
private theorem n2697_0_0j1 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2697_0_0v (by simp) n2697_0_0t1
private theorem n2697_0_0j2 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2697_0_0v (by simp) n2697_0_0t2
private theorem n2697_0_0j3 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2697_0_0v (by simp) n2697_0_0t3
private theorem n2697_0_0j5 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2697_0_0v (by simp) n2697_0_0t5
private theorem n2697_0_0j6 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2697_0_0v (fun _ => activeSpan124) n2697_0_0t6
private theorem n2697_0_0j7 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2697_0_0v (by simp) n2697_0_0t7
private theorem n2697_0_0j8 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2697_0_0v (by simp) n2697_0_0t8
private theorem n2697_0_0j9 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2697_0_0v (by simp) n2697_0_0t9
private theorem n2697_0_0j4 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2697_valid endpointValue2698_valid endpointPass2697_4
private theorem n2697_0_0j10 : SpanFeatureComponent (atomOwner ⟨2697,by decide⟩) 124 (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) (⟨34439,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2697_valid endpointValue2698_valid endpointPass2697_10
theorem atomReplay2697 : Numerics.SpanFeatureBounds (atomOwner ⟨2697,by decide⟩) (atomSpan ⟨2697,by decide⟩) (atomLeft ⟨2697,by decide⟩) (atomRight ⟨2697,by decide⟩) := by
  have hs : atomSpan ⟨2697,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2697,by decide⟩ = (⟨28211989409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2697,by decide⟩ = (⟨34439,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2697_0_0j0
  · exact n2697_0_0j1
  · exact n2697_0_0j2
  · exact n2697_0_0j3
  · exact n2697_0_0j4
  · exact n2697_0_0j5
  · exact n2697_0_0j6
  · exact n2697_0_0j7
  · exact n2697_0_0j8
  · exact n2697_0_0j9
  · exact n2697_0_0j10
private theorem n2698_0_0j0 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2698_0_0v (by simp) n2698_0_0t0
private theorem n2698_0_0j1 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2698_0_0v (by simp) n2698_0_0t1
private theorem n2698_0_0j2 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2698_0_0v (by simp) n2698_0_0t2
private theorem n2698_0_0j3 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2698_0_0v (by simp) n2698_0_0t3
private theorem n2698_0_0j5 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2698_0_0v (by simp) n2698_0_0t5
private theorem n2698_0_0j6 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2698_0_0v (fun _ => activeSpan124) n2698_0_0t6
private theorem n2698_0_0j7 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2698_0_0v (by simp) n2698_0_0t7
private theorem n2698_0_0j8 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2698_0_0v (by simp) n2698_0_0t8
private theorem n2698_0_0j9 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2698_0_0v (by simp) n2698_0_0t9
private theorem n2698_0_0j4 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2698_valid endpointValue2699_valid endpointPass2698_4
private theorem n2698_0_0j10 : SpanFeatureComponent (atomOwner ⟨2698,by decide⟩) 124 (⟨34439,55296,by decide,by decide⟩ : ℚ) (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2698_valid endpointValue2699_valid endpointPass2698_10
theorem atomReplay2698 : Numerics.SpanFeatureBounds (atomOwner ⟨2698,by decide⟩) (atomSpan ⟨2698,by decide⟩) (atomLeft ⟨2698,by decide⟩) (atomRight ⟨2698,by decide⟩) := by
  have hs : atomSpan ⟨2698,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2698,by decide⟩ = (⟨34439,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2698,by decide⟩ = (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2698_0_0j0
  · exact n2698_0_0j1
  · exact n2698_0_0j2
  · exact n2698_0_0j3
  · exact n2698_0_0j4
  · exact n2698_0_0j5
  · exact n2698_0_0j6
  · exact n2698_0_0j7
  · exact n2698_0_0j8
  · exact n2698_0_0j9
  · exact n2698_0_0j10
private theorem n2699_0_0j0 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2699_0_0v (by simp) n2699_0_0t0
private theorem n2699_0_0j1 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2699_0_0v (by simp) n2699_0_0t1
private theorem n2699_0_0j2 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2699_0_0v (by simp) n2699_0_0t2
private theorem n2699_0_0j3 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2699_0_0v (by simp) n2699_0_0t3
private theorem n2699_0_0j5 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2699_0_0v (by simp) n2699_0_0t5
private theorem n2699_0_0j6 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2699_0_0v (fun _ => activeSpan124) n2699_0_0t6
private theorem n2699_0_0j7 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2699_0_0v (by simp) n2699_0_0t7
private theorem n2699_0_0j8 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2699_0_0v (by simp) n2699_0_0t8
private theorem n2699_0_0j9 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2699_0_0v (by simp) n2699_0_0t9
private theorem n2699_0_0j4 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2699_valid endpointValue2700_valid endpointPass2699_4
private theorem n2699_0_0j10 : SpanFeatureComponent (atomOwner ⟨2699,by decide⟩) 124 (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) (⟨141066535,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2699_valid endpointValue2700_valid endpointPass2699_10
theorem atomReplay2699 : Numerics.SpanFeatureBounds (atomOwner ⟨2699,by decide⟩) (atomSpan ⟨2699,by decide⟩) (atomLeft ⟨2699,by decide⟩) (atomRight ⟨2699,by decide⟩) := by
  have hs : atomSpan ⟨2699,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2699,by decide⟩ = (⟨1044921037,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2699,by decide⟩ = (⟨141066535,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2699_0_0j0
  · exact n2699_0_0j1
  · exact n2699_0_0j2
  · exact n2699_0_0j3
  · exact n2699_0_0j4
  · exact n2699_0_0j5
  · exact n2699_0_0j6
  · exact n2699_0_0j7
  · exact n2699_0_0j8
  · exact n2699_0_0j9
  · exact n2699_0_0j10
private theorem n2700_0_0j0 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2700_0_0v (by simp) n2700_0_0t0
private theorem n2700_0_0j1 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2700_0_0v (by simp) n2700_0_0t1
private theorem n2700_0_0j2 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2700_0_0v (by simp) n2700_0_0t2
private theorem n2700_0_0j3 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2700_0_0v (by simp) n2700_0_0t3
private theorem n2700_0_0j5 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2700_0_0v (by simp) n2700_0_0t5
private theorem n2700_0_0j6 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2700_0_0v (fun _ => activeSpan124) n2700_0_0t6
private theorem n2700_0_0j7 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2700_0_0v (by simp) n2700_0_0t7
private theorem n2700_0_0j8 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2700_0_0v (by simp) n2700_0_0t8
private theorem n2700_0_0j9 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2700_0_0v (by simp) n2700_0_0t9
private theorem n2700_0_0j4 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2700_valid endpointValue2701_valid endpointPass2700_4
private theorem n2700_0_0j10 : SpanFeatureComponent (atomOwner ⟨2700,by decide⟩) 124 (⟨141066535,226492416,by decide,by decide⟩ : ℚ) (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2700_valid endpointValue2701_valid endpointPass2700_10
theorem atomReplay2700 : Numerics.SpanFeatureBounds (atomOwner ⟨2700,by decide⟩) (atomSpan ⟨2700,by decide⟩) (atomLeft ⟨2700,by decide⟩) (atomRight ⟨2700,by decide⟩) := by
  have hs : atomSpan ⟨2700,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2700,by decide⟩ = (⟨141066535,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2700,by decide⟩ = (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2700_0_0j0
  · exact n2700_0_0j1
  · exact n2700_0_0j2
  · exact n2700_0_0j3
  · exact n2700_0_0j4
  · exact n2700_0_0j5
  · exact n2700_0_0j6
  · exact n2700_0_0j7
  · exact n2700_0_0j8
  · exact n2700_0_0j9
  · exact n2700_0_0j10
private theorem n2701_0_0j0 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2701_0_0v (by simp) n2701_0_0t0
private theorem n2701_0_0j1 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2701_0_0v (by simp) n2701_0_0t1
private theorem n2701_0_0j2 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2701_0_0v (by simp) n2701_0_0t2
private theorem n2701_0_0j3 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2701_0_0v (by simp) n2701_0_0t3
private theorem n2701_0_0j5 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2701_0_0v (by simp) n2701_0_0t5
private theorem n2701_0_0j6 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2701_0_0v (fun _ => activeSpan124) n2701_0_0t6
private theorem n2701_0_0j7 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2701_0_0v (by simp) n2701_0_0t7
private theorem n2701_0_0j8 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2701_0_0v (by simp) n2701_0_0t8
private theorem n2701_0_0j9 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2701_0_0v (by simp) n2701_0_0t9
private theorem n2701_0_0j4 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2701_valid endpointValue2702_valid endpointPass2701_4
private theorem n2701_0_0j10 : SpanFeatureComponent (atomOwner ⟨2701,by decide⟩) 124 (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) (⟨16327653,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2701_valid endpointValue2702_valid endpointPass2701_10
theorem atomReplay2701 : Numerics.SpanFeatureBounds (atomOwner ⟨2701,by decide⟩) (atomSpan ⟨2701,by decide⟩) (atomLeft ⟨2701,by decide⟩) (atomRight ⟨2701,by decide⟩) := by
  have hs : atomSpan ⟨2701,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2701,by decide⟩ = (⟨28213745797,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2701,by decide⟩ = (⟨16327653,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2701_0_0j0
  · exact n2701_0_0j1
  · exact n2701_0_0j2
  · exact n2701_0_0j3
  · exact n2701_0_0j4
  · exact n2701_0_0j5
  · exact n2701_0_0j6
  · exact n2701_0_0j7
  · exact n2701_0_0j8
  · exact n2701_0_0j9
  · exact n2701_0_0j10
private theorem n2702_0_0j0 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2702_0_0v (by simp) n2702_0_0t0
private theorem n2702_0_0j1 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2702_0_0v (by simp) n2702_0_0t1
private theorem n2702_0_0j2 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2702_0_0v (by simp) n2702_0_0t2
private theorem n2702_0_0j3 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2702_0_0v (by simp) n2702_0_0t3
private theorem n2702_0_0j5 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2702_0_0v (by simp) n2702_0_0t5
private theorem n2702_0_0j6 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2702_0_0v (fun _ => activeSpan124) n2702_0_0t6
private theorem n2702_0_0j7 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2702_0_0v (by simp) n2702_0_0t7
private theorem n2702_0_0j8 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2702_0_0v (by simp) n2702_0_0t8
private theorem n2702_0_0j9 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2702_0_0v (by simp) n2702_0_0t9
private theorem n2702_0_0j4 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2702_valid endpointValue2703_valid endpointPass2702_4
private theorem n2702_0_0j10 : SpanFeatureComponent (atomOwner ⟨2702,by decide⟩) 124 (⟨16327653,26214400,by decide,by decide⟩ : ℚ) (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2702_valid endpointValue2703_valid endpointPass2702_10
theorem atomReplay2702 : Numerics.SpanFeatureBounds (atomOwner ⟨2702,by decide⟩) (atomSpan ⟨2702,by decide⟩) (atomLeft ⟨2702,by decide⟩) (atomRight ⟨2702,by decide⟩) := by
  have hs : atomSpan ⟨2702,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2702,by decide⟩ = (⟨16327653,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2702,by decide⟩ = (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2702_0_0j0
  · exact n2702_0_0j1
  · exact n2702_0_0j2
  · exact n2702_0_0j3
  · exact n2702_0_0j4
  · exact n2702_0_0j5
  · exact n2702_0_0j6
  · exact n2702_0_0j7
  · exact n2702_0_0j8
  · exact n2702_0_0j9
  · exact n2702_0_0j10
private theorem n2703_0_0j0 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2703_0_0v (by simp) n2703_0_0t0
private theorem n2703_0_0j1 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2703_0_0v (by simp) n2703_0_0t1
private theorem n2703_0_0j2 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2703_0_0v (by simp) n2703_0_0t2
private theorem n2703_0_0j3 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2703_0_0v (by simp) n2703_0_0t3
private theorem n2703_0_0j5 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2703_0_0v (by simp) n2703_0_0t5
private theorem n2703_0_0j6 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2703_0_0v (fun _ => activeSpan124) n2703_0_0t6
private theorem n2703_0_0j7 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2703_0_0v (by simp) n2703_0_0t7
private theorem n2703_0_0j8 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2703_0_0v (by simp) n2703_0_0t8
private theorem n2703_0_0j9 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2703_0_0v (by simp) n2703_0_0t9
private theorem n2703_0_0j4 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2703_valid endpointValue2704_valid endpointPass2703_4
private theorem n2703_0_0j10 : SpanFeatureComponent (atomOwner ⟨2703,by decide⟩) 124 (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2703_valid endpointValue2704_valid endpointPass2703_10
theorem atomReplay2703 : Numerics.SpanFeatureBounds (atomOwner ⟨2703,by decide⟩) (atomSpan ⟨2703,by decide⟩) (atomLeft ⟨2703,by decide⟩) (atomRight ⟨2703,by decide⟩) := by
  have hs : atomSpan ⟨2703,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2703,by decide⟩ = (⟨5642924551,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2703,by decide⟩ = (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2703_0_0j0
  · exact n2703_0_0j1
  · exact n2703_0_0j2
  · exact n2703_0_0j3
  · exact n2703_0_0j4
  · exact n2703_0_0j5
  · exact n2703_0_0j6
  · exact n2703_0_0j7
  · exact n2703_0_0j8
  · exact n2703_0_0j9
  · exact n2703_0_0j10
private theorem n2704_0_0j0 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2704_0_0v (by simp) n2704_0_0t0
private theorem n2704_0_0j1 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2704_0_0v (by simp) n2704_0_0t1
private theorem n2704_0_0j2 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2704_0_0v (by simp) n2704_0_0t2
private theorem n2704_0_0j3 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2704_0_0v (by simp) n2704_0_0t3
private theorem n2704_0_0j5 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2704_0_0v (by simp) n2704_0_0t5
private theorem n2704_0_0j6 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2704_0_0v (fun _ => activeSpan124) n2704_0_0t6
private theorem n2704_0_0j7 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2704_0_0v (by simp) n2704_0_0t7
private theorem n2704_0_0j8 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2704_0_0v (by simp) n2704_0_0t8
private theorem n2704_0_0j9 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2704_0_0v (by simp) n2704_0_0t9
private theorem n2704_0_0j4 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2704_valid endpointValue2705_valid endpointPass2704_4
private theorem n2704_0_0j10 : SpanFeatureComponent (atomOwner ⟨2704,by decide⟩) 124 (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) (⟨41800739,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2704_valid endpointValue2705_valid endpointPass2704_10
theorem atomReplay2704 : Numerics.SpanFeatureBounds (atomOwner ⟨2704,by decide⟩) (atomSpan ⟨2704,by decide⟩) (atomLeft ⟨2704,by decide⟩) (atomRight ⟨2704,by decide⟩) := by
  have hs : atomSpan ⟨2704,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2704,by decide⟩ = (⟨3526882613,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2704,by decide⟩ = (⟨41800739,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2704_0_0j0
  · exact n2704_0_0j1
  · exact n2704_0_0j2
  · exact n2704_0_0j3
  · exact n2704_0_0j4
  · exact n2704_0_0j5
  · exact n2704_0_0j6
  · exact n2704_0_0j7
  · exact n2704_0_0j8
  · exact n2704_0_0j9
  · exact n2704_0_0j10
private theorem n2705_0_0j0 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2705_0_0v (by simp) n2705_0_0t0
private theorem n2705_0_0j1 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2705_0_0v (by simp) n2705_0_0t1
private theorem n2705_0_0j2 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2705_0_0v (by simp) n2705_0_0t2
private theorem n2705_0_0j3 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2705_0_0v (by simp) n2705_0_0t3
private theorem n2705_0_0j5 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2705_0_0v (by simp) n2705_0_0t5
private theorem n2705_0_0j6 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2705_0_0v (fun _ => activeSpan124) n2705_0_0t6
private theorem n2705_0_0j7 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2705_0_0v (by simp) n2705_0_0t7
private theorem n2705_0_0j8 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2705_0_0v (by simp) n2705_0_0t8
private theorem n2705_0_0j9 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2705_0_0v (by simp) n2705_0_0t9
private theorem n2705_0_0j4 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2705_valid endpointValue2706_valid endpointPass2705_4
private theorem n2705_0_0j10 : SpanFeatureComponent (atomOwner ⟨2705,by decide⟩) 124 (⟨41800739,67108864,by decide,by decide⟩ : ℚ) (⟨55109251,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2705_valid endpointValue2706_valid endpointPass2705_10
theorem atomReplay2705 : Numerics.SpanFeatureBounds (atomOwner ⟨2705,by decide⟩) (atomSpan ⟨2705,by decide⟩) (atomLeft ⟨2705,by decide⟩) (atomRight ⟨2705,by decide⟩) := by
  have hs : atomSpan ⟨2705,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2705,by decide⟩ = (⟨41800739,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2705,by decide⟩ = (⟨55109251,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2705_0_0j0
  · exact n2705_0_0j1
  · exact n2705_0_0j2
  · exact n2705_0_0j3
  · exact n2705_0_0j4
  · exact n2705_0_0j5
  · exact n2705_0_0j6
  · exact n2705_0_0j7
  · exact n2705_0_0j8
  · exact n2705_0_0j9
  · exact n2705_0_0j10
private theorem n2706_0_0j0 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2706_0_0v (by simp) n2706_0_0t0
private theorem n2706_0_0j1 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2706_0_0v (by simp) n2706_0_0t1
private theorem n2706_0_0j2 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2706_0_0v (by simp) n2706_0_0t2
private theorem n2706_0_0j3 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2706_0_0v (by simp) n2706_0_0t3
private theorem n2706_0_0j5 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2706_0_0v (by simp) n2706_0_0t5
private theorem n2706_0_0j6 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2706_0_0v (fun _ => activeSpan124) n2706_0_0t6
private theorem n2706_0_0j7 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2706_0_0v (by simp) n2706_0_0t7
private theorem n2706_0_0j8 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2706_0_0v (by simp) n2706_0_0t8
private theorem n2706_0_0j9 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2706_0_0v (by simp) n2706_0_0t9
private theorem n2706_0_0j4 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2706_valid endpointValue2707_valid endpointPass2706_4
private theorem n2706_0_0j10 : SpanFeatureComponent (atomOwner ⟨2706,by decide⟩) 124 (⟨55109251,88473600,by decide,by decide⟩ : ℚ) (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2706_valid endpointValue2707_valid endpointPass2706_10
theorem atomReplay2706 : Numerics.SpanFeatureBounds (atomOwner ⟨2706,by decide⟩) (atomSpan ⟨2706,by decide⟩) (atomLeft ⟨2706,by decide⟩) (atomRight ⟨2706,by decide⟩) := by
  have hs : atomSpan ⟨2706,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2706,by decide⟩ = (⟨55109251,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2706,by decide⟩ = (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2706_0_0j0
  · exact n2706_0_0j1
  · exact n2706_0_0j2
  · exact n2706_0_0j3
  · exact n2706_0_0j4
  · exact n2706_0_0j5
  · exact n2706_0_0j6
  · exact n2706_0_0j7
  · exact n2706_0_0j8
  · exact n2706_0_0j9
  · exact n2706_0_0j10
private theorem n2707_0_0j0 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2707_0_0v (by simp) n2707_0_0t0
private theorem n2707_0_0j1 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2707_0_0v (by simp) n2707_0_0t1
private theorem n2707_0_0j2 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2707_0_0v (by simp) n2707_0_0t2
private theorem n2707_0_0j3 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2707_0_0v (by simp) n2707_0_0t3
private theorem n2707_0_0j5 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2707_0_0v (by simp) n2707_0_0t5
private theorem n2707_0_0j6 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2707_0_0v (fun _ => activeSpan124) n2707_0_0t6
private theorem n2707_0_0j7 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2707_0_0v (by simp) n2707_0_0t7
private theorem n2707_0_0j8 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2707_0_0v (by simp) n2707_0_0t8
private theorem n2707_0_0j9 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2707_0_0v (by simp) n2707_0_0t9
private theorem n2707_0_0j4 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2707_valid endpointValue2708_valid endpointPass2707_4
private theorem n2707_0_0j10 : SpanFeatureComponent (atomOwner ⟨2707,by decide⟩) 124 (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) (⟨26126677,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2707_valid endpointValue2708_valid endpointPass2707_10
theorem atomReplay2707 : Numerics.SpanFeatureBounds (atomOwner ⟨2707,by decide⟩) (atomSpan ⟨2707,by decide⟩) (atomLeft ⟨2707,by decide⟩) (atomRight ⟨2707,by decide⟩) := by
  have hs : atomSpan ⟨2707,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2707,by decide⟩ = (⟨28216373959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2707,by decide⟩ = (⟨26126677,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2707_0_0j0
  · exact n2707_0_0j1
  · exact n2707_0_0j2
  · exact n2707_0_0j3
  · exact n2707_0_0j4
  · exact n2707_0_0j5
  · exact n2707_0_0j6
  · exact n2707_0_0j7
  · exact n2707_0_0j8
  · exact n2707_0_0j9
  · exact n2707_0_0j10
private theorem n2708_0_0j0 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2708_0_0v (by simp) n2708_0_0t0
private theorem n2708_0_0j1 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2708_0_0v (by simp) n2708_0_0t1
private theorem n2708_0_0j2 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2708_0_0v (by simp) n2708_0_0t2
private theorem n2708_0_0j3 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2708_0_0v (by simp) n2708_0_0t3
private theorem n2708_0_0j5 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2708_0_0v (by simp) n2708_0_0t5
private theorem n2708_0_0j6 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2708_0_0v (fun _ => activeSpan124) n2708_0_0t6
private theorem n2708_0_0j7 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2708_0_0v (by simp) n2708_0_0t7
private theorem n2708_0_0j8 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2708_0_0v (by simp) n2708_0_0t8
private theorem n2708_0_0j9 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2708_0_0v (by simp) n2708_0_0t9
private theorem n2708_0_0j4 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2708_valid endpointValue2709_valid endpointPass2708_4
private theorem n2708_0_0j10 : SpanFeatureComponent (atomOwner ⟨2708,by decide⟩) 124 (⟨26126677,41943040,by decide,by decide⟩ : ℚ) (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2708_valid endpointValue2709_valid endpointPass2708_10
theorem atomReplay2708 : Numerics.SpanFeatureBounds (atomOwner ⟨2708,by decide⟩) (atomSpan ⟨2708,by decide⟩) (atomLeft ⟨2708,by decide⟩) (atomRight ⟨2708,by decide⟩) := by
  have hs : atomSpan ⟨2708,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2708,by decide⟩ = (⟨26126677,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2708,by decide⟩ = (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2708_0_0j0
  · exact n2708_0_0j1
  · exact n2708_0_0j2
  · exact n2708_0_0j3
  · exact n2708_0_0j4
  · exact n2708_0_0j5
  · exact n2708_0_0j6
  · exact n2708_0_0j7
  · exact n2708_0_0j8
  · exact n2708_0_0j9
  · exact n2708_0_0j10
private theorem n2709_0_0j0 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2709_0_0v (by simp) n2709_0_0t0
private theorem n2709_0_0j1 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2709_0_0v (by simp) n2709_0_0t1
private theorem n2709_0_0j2 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2709_0_0v (by simp) n2709_0_0t2
private theorem n2709_0_0j3 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2709_0_0v (by simp) n2709_0_0t3
private theorem n2709_0_0j5 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2709_0_0v (by simp) n2709_0_0t5
private theorem n2709_0_0j6 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2709_0_0v (fun _ => activeSpan124) n2709_0_0t6
private theorem n2709_0_0j7 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2709_0_0v (by simp) n2709_0_0t7
private theorem n2709_0_0j8 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2709_0_0v (by simp) n2709_0_0t8
private theorem n2709_0_0j9 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2709_0_0v (by simp) n2709_0_0t9
private theorem n2709_0_0j4 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2709_valid endpointValue2710_valid endpointPass2709_4
private theorem n2709_0_0j10 : SpanFeatureComponent (atomOwner ⟨2709,by decide⟩) 124 (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) (⟨17636053,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2709_valid endpointValue2710_valid endpointPass2709_10
theorem atomReplay2709 : Numerics.SpanFeatureBounds (atomOwner ⟨2709,by decide⟩) (atomSpan ⟨2709,by decide⟩) (atomLeft ⟨2709,by decide⟩) (atomRight ⟨2709,by decide⟩) := by
  have hs : atomSpan ⟨2709,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2709,by decide⟩ = (⟨28217248109,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2709,by decide⟩ = (⟨17636053,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2709_0_0j0
  · exact n2709_0_0j1
  · exact n2709_0_0j2
  · exact n2709_0_0j3
  · exact n2709_0_0j4
  · exact n2709_0_0j5
  · exact n2709_0_0j6
  · exact n2709_0_0j7
  · exact n2709_0_0j8
  · exact n2709_0_0j9
  · exact n2709_0_0j10
private theorem n2710_0_0j0 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2710_0_0v (by simp) n2710_0_0t0
private theorem n2710_0_0j1 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2710_0_0v (by simp) n2710_0_0t1
private theorem n2710_0_0j2 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2710_0_0v (by simp) n2710_0_0t2
private theorem n2710_0_0j3 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2710_0_0v (by simp) n2710_0_0t3
private theorem n2710_0_0j5 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2710_0_0v (by simp) n2710_0_0t5
private theorem n2710_0_0j6 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2710_0_0v (fun _ => activeSpan124) n2710_0_0t6
private theorem n2710_0_0j7 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2710_0_0v (by simp) n2710_0_0t7
private theorem n2710_0_0j8 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2710_0_0v (by simp) n2710_0_0t8
private theorem n2710_0_0j9 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2710_0_0v (by simp) n2710_0_0t9
private theorem n2710_0_0j4 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2710_valid endpointValue2711_valid endpointPass2710_4
private theorem n2710_0_0j10 : SpanFeatureComponent (atomOwner ⟨2710,by decide⟩) 124 (⟨17636053,28311552,by decide,by decide⟩ : ℚ) (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2710_valid endpointValue2711_valid endpointPass2710_10
theorem atomReplay2710 : Numerics.SpanFeatureBounds (atomOwner ⟨2710,by decide⟩) (atomSpan ⟨2710,by decide⟩) (atomLeft ⟨2710,by decide⟩) (atomRight ⟨2710,by decide⟩) := by
  have hs : atomSpan ⟨2710,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2710,by decide⟩ = (⟨17636053,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2710,by decide⟩ = (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2710_0_0j0
  · exact n2710_0_0j1
  · exact n2710_0_0j2
  · exact n2710_0_0j3
  · exact n2710_0_0j4
  · exact n2710_0_0j5
  · exact n2710_0_0j6
  · exact n2710_0_0j7
  · exact n2710_0_0j8
  · exact n2710_0_0j9
  · exact n2710_0_0j10
private theorem n2711_0_0j0 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2711_0_0v (by simp) n2711_0_0t0
private theorem n2711_0_0j1 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2711_0_0v (by simp) n2711_0_0t1
private theorem n2711_0_0j2 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2711_0_0v (by simp) n2711_0_0t2
private theorem n2711_0_0j3 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2711_0_0v (by simp) n2711_0_0t3
private theorem n2711_0_0j5 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2711_0_0v (by simp) n2711_0_0t5
private theorem n2711_0_0j6 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2711_0_0v (fun _ => activeSpan124) n2711_0_0t6
private theorem n2711_0_0j7 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2711_0_0v (by simp) n2711_0_0t7
private theorem n2711_0_0j8 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2711_0_0v (by simp) n2711_0_0t8
private theorem n2711_0_0j9 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2711_0_0v (by simp) n2711_0_0t9
private theorem n2711_0_0j4 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2711_valid endpointValue2712_valid endpointPass2711_4
private theorem n2711_0_0j10 : SpanFeatureComponent (atomOwner ⟨2711,by decide⟩) 124 (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2711_valid endpointValue2712_valid endpointPass2711_10
theorem atomReplay2711 : Numerics.SpanFeatureBounds (atomOwner ⟨2711,by decide⟩) (atomSpan ⟨2711,by decide⟩) (atomLeft ⟨2711,by decide⟩) (atomRight ⟨2711,by decide⟩) := by
  have hs : atomSpan ⟨2711,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2711,by decide⟩ = (⟨1045115601,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2711,by decide⟩ = (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2711_0_0j0
  · exact n2711_0_0j1
  · exact n2711_0_0j2
  · exact n2711_0_0j3
  · exact n2711_0_0j4
  · exact n2711_0_0j5
  · exact n2711_0_0j6
  · exact n2711_0_0j7
  · exact n2711_0_0j8
  · exact n2711_0_0j9
  · exact n2711_0_0j10
private theorem n2712_0_0j0 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2712_0_0v (by simp) n2712_0_0t0
private theorem n2712_0_0j1 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2712_0_0v (by simp) n2712_0_0t1
private theorem n2712_0_0j2 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2712_0_0v (by simp) n2712_0_0t2
private theorem n2712_0_0j3 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2712_0_0v (by simp) n2712_0_0t3
private theorem n2712_0_0j5 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2712_0_0v (by simp) n2712_0_0t5
private theorem n2712_0_0j6 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2712_0_0v (fun _ => activeSpan124) n2712_0_0t6
private theorem n2712_0_0j7 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2712_0_0v (by simp) n2712_0_0t7
private theorem n2712_0_0j8 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2712_0_0v (by simp) n2712_0_0t8
private theorem n2712_0_0j9 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2712_0_0v (by simp) n2712_0_0t9
private theorem n2712_0_0j4 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2712_valid endpointValue2713_valid endpointPass2712_4
private theorem n2712_0_0j10 : SpanFeatureComponent (atomOwner ⟨2712,by decide⟩) 124 (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2712_valid endpointValue2713_valid endpointPass2712_10
theorem atomReplay2712 : Numerics.SpanFeatureBounds (atomOwner ⟨2712,by decide⟩) (atomSpan ⟨2712,by decide⟩) (atomLeft ⟨2712,by decide⟩) (atomRight ⟨2712,by decide⟩) := by
  have hs : atomSpan ⟨2712,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2712,by decide⟩ = (⟨3527319673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2712,by decide⟩ = (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2712_0_0j0
  · exact n2712_0_0j1
  · exact n2712_0_0j2
  · exact n2712_0_0j3
  · exact n2712_0_0j4
  · exact n2712_0_0j5
  · exact n2712_0_0j6
  · exact n2712_0_0j7
  · exact n2712_0_0j8
  · exact n2712_0_0j9
  · exact n2712_0_0j10
private theorem n2713_0_0j0 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2713_0_0v (by simp) n2713_0_0t0
private theorem n2713_0_0j1 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2713_0_0v (by simp) n2713_0_0t1
private theorem n2713_0_0j2 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2713_0_0v (by simp) n2713_0_0t2
private theorem n2713_0_0j3 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2713_0_0v (by simp) n2713_0_0t3
private theorem n2713_0_0j5 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2713_0_0v (by simp) n2713_0_0t5
private theorem n2713_0_0j6 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2713_0_0v (fun _ => activeSpan124) n2713_0_0t6
private theorem n2713_0_0j7 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2713_0_0v (by simp) n2713_0_0t7
private theorem n2713_0_0j8 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2713_0_0v (by simp) n2713_0_0t8
private theorem n2713_0_0j9 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2713_0_0v (by simp) n2713_0_0t9
private theorem n2713_0_0j4 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2713_valid endpointValue2714_valid endpointPass2713_4
private theorem n2713_0_0j10 : SpanFeatureComponent (atomOwner ⟨2713,by decide⟩) 124 (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) (⟨255167,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2713_valid endpointValue2714_valid endpointPass2713_10
theorem atomReplay2713 : Numerics.SpanFeatureBounds (atomOwner ⟨2713,by decide⟩) (atomSpan ⟨2713,by decide⟩) (atomLeft ⟨2713,by decide⟩) (atomRight ⟨2713,by decide⟩) := by
  have hs : atomSpan ⟨2713,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2713,by decide⟩ = (⟨5643798653,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2713,by decide⟩ = (⟨255167,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2713_0_0j0
  · exact n2713_0_0j1
  · exact n2713_0_0j2
  · exact n2713_0_0j3
  · exact n2713_0_0j4
  · exact n2713_0_0j5
  · exact n2713_0_0j6
  · exact n2713_0_0j7
  · exact n2713_0_0j8
  · exact n2713_0_0j9
  · exact n2713_0_0j10
private theorem n2714_0_0j0 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2714_0_0v (by simp) n2714_0_0t0
private theorem n2714_0_0j1 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2714_0_0v (by simp) n2714_0_0t1
private theorem n2714_0_0j2 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2714_0_0v (by simp) n2714_0_0t2
private theorem n2714_0_0j3 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2714_0_0v (by simp) n2714_0_0t3
private theorem n2714_0_0j5 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2714_0_0v (by simp) n2714_0_0t5
private theorem n2714_0_0j6 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2714_0_0v (fun _ => activeSpan124) n2714_0_0t6
private theorem n2714_0_0j7 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2714_0_0v (by simp) n2714_0_0t7
private theorem n2714_0_0j8 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2714_0_0v (by simp) n2714_0_0t8
private theorem n2714_0_0j9 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2714_0_0v (by simp) n2714_0_0t9
private theorem n2714_0_0j4 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2714_valid endpointValue2715_valid endpointPass2714_4
private theorem n2714_0_0j10 : SpanFeatureComponent (atomOwner ⟨2714,by decide⟩) 124 (⟨255167,409600,by decide,by decide⟩ : ℚ) (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2714_valid endpointValue2715_valid endpointPass2714_10
theorem atomReplay2714 : Numerics.SpanFeatureBounds (atomOwner ⟨2714,by decide⟩) (atomSpan ⟨2714,by decide⟩) (atomLeft ⟨2714,by decide⟩) (atomRight ⟨2714,by decide⟩) := by
  have hs : atomSpan ⟨2714,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2714,by decide⟩ = (⟨255167,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2714,by decide⟩ = (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2714_0_0j0
  · exact n2714_0_0j1
  · exact n2714_0_0j2
  · exact n2714_0_0j3
  · exact n2714_0_0j4
  · exact n2714_0_0j5
  · exact n2714_0_0j6
  · exact n2714_0_0j7
  · exact n2714_0_0j8
  · exact n2714_0_0j9
  · exact n2714_0_0j10
private theorem n2715_0_0j0 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2715_0_0v (by simp) n2715_0_0t0
private theorem n2715_0_0j1 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2715_0_0v (by simp) n2715_0_0t1
private theorem n2715_0_0j2 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2715_0_0v (by simp) n2715_0_0t2
private theorem n2715_0_0j3 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2715_0_0v (by simp) n2715_0_0t3
private theorem n2715_0_0j5 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2715_0_0v (by simp) n2715_0_0t5
private theorem n2715_0_0j6 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2715_0_0v (fun _ => activeSpan124) n2715_0_0t6
private theorem n2715_0_0j7 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2715_0_0v (by simp) n2715_0_0t7
private theorem n2715_0_0j8 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2715_0_0v (by simp) n2715_0_0t8
private theorem n2715_0_0j9 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2715_0_0v (by simp) n2715_0_0t9
private theorem n2715_0_0j4 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2715_valid endpointValue2716_valid endpointPass2715_4
private theorem n2715_0_0j10 : SpanFeatureComponent (atomOwner ⟨2715,by decide⟩) 124 (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2715_valid endpointValue2716_valid endpointPass2715_10
theorem atomReplay2715 : Numerics.SpanFeatureBounds (atomOwner ⟨2715,by decide⟩) (atomSpan ⟨2715,by decide⟩) (atomLeft ⟨2715,by decide⟩) (atomRight ⟨2715,by decide⟩) := by
  have hs : atomSpan ⟨2715,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2715,by decide⟩ = (⟨1128794567,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2715,by decide⟩ = (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2715_0_0j0
  · exact n2715_0_0j1
  · exact n2715_0_0j2
  · exact n2715_0_0j3
  · exact n2715_0_0j4
  · exact n2715_0_0j5
  · exact n2715_0_0j6
  · exact n2715_0_0j7
  · exact n2715_0_0j8
  · exact n2715_0_0j9
  · exact n2715_0_0j10
private theorem n2716_0_0j0 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2716_0_0v (by simp) n2716_0_0t0
private theorem n2716_0_0j1 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2716_0_0v (by simp) n2716_0_0t1
private theorem n2716_0_0j2 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2716_0_0v (by simp) n2716_0_0t2
private theorem n2716_0_0j3 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2716_0_0v (by simp) n2716_0_0t3
private theorem n2716_0_0j5 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2716_0_0v (by simp) n2716_0_0t5
private theorem n2716_0_0j6 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2716_0_0v (fun _ => activeSpan124) n2716_0_0t6
private theorem n2716_0_0j7 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2716_0_0v (by simp) n2716_0_0t7
private theorem n2716_0_0j8 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2716_0_0v (by simp) n2716_0_0t8
private theorem n2716_0_0j9 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2716_0_0v (by simp) n2716_0_0t9
private theorem n2716_0_0j4 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2716_valid endpointValue2717_valid endpointPass2716_4
private theorem n2716_0_0j10 : SpanFeatureComponent (atomOwner ⟨2716,by decide⟩) 124 (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2716_valid endpointValue2717_valid endpointPass2716_10
theorem atomReplay2716 : Numerics.SpanFeatureBounds (atomOwner ⟨2716,by decide⟩) (atomSpan ⟨2716,by decide⟩) (atomLeft ⟨2716,by decide⟩) (atomRight ⟨2716,by decide⟩) := by
  have hs : atomSpan ⟨2716,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2716,by decide⟩ = (⟨3527537399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2716,by decide⟩ = (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2716_0_0j0
  · exact n2716_0_0j1
  · exact n2716_0_0j2
  · exact n2716_0_0j3
  · exact n2716_0_0j4
  · exact n2716_0_0j5
  · exact n2716_0_0j6
  · exact n2716_0_0j7
  · exact n2716_0_0j8
  · exact n2716_0_0j9
  · exact n2716_0_0j10
private theorem n2717_0_0j0 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2717_0_0v (by simp) n2717_0_0t0
private theorem n2717_0_0j1 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2717_0_0v (by simp) n2717_0_0t1
private theorem n2717_0_0j2 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2717_0_0v (by simp) n2717_0_0t2
private theorem n2717_0_0j3 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2717_0_0v (by simp) n2717_0_0t3
private theorem n2717_0_0j5 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2717_0_0v (by simp) n2717_0_0t5
private theorem n2717_0_0j6 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2717_0_0v (fun _ => activeSpan124) n2717_0_0t6
private theorem n2717_0_0j7 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2717_0_0v (by simp) n2717_0_0t7
private theorem n2717_0_0j8 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2717_0_0v (by simp) n2717_0_0t8
private theorem n2717_0_0j9 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2717_0_0v (by simp) n2717_0_0t9
private theorem n2717_0_0j4 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2717_valid endpointValue2718_valid endpointPass2717_4
private theorem n2717_0_0j10 : SpanFeatureComponent (atomOwner ⟨2717,by decide⟩) 124 (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) (⟨88191151,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2717_valid endpointValue2718_valid endpointPass2717_10
theorem atomReplay2717 : Numerics.SpanFeatureBounds (atomOwner ⟨2717,by decide⟩) (atomSpan ⟨2717,by decide⟩) (atomLeft ⟨2717,by decide⟩) (atomRight ⟨2717,by decide⟩) := by
  have hs : atomSpan ⟨2717,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2717,by decide⟩ = (⟨1045212367,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2717,by decide⟩ = (⟨88191151,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2717_0_0j0
  · exact n2717_0_0j1
  · exact n2717_0_0j2
  · exact n2717_0_0j3
  · exact n2717_0_0j4
  · exact n2717_0_0j5
  · exact n2717_0_0j6
  · exact n2717_0_0j7
  · exact n2717_0_0j8
  · exact n2717_0_0j9
  · exact n2717_0_0j10
private theorem n2718_0_0j0 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2718_0_0v (by simp) n2718_0_0t0
private theorem n2718_0_0j1 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2718_0_0v (by simp) n2718_0_0t1
private theorem n2718_0_0j2 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2718_0_0v (by simp) n2718_0_0t2
private theorem n2718_0_0j3 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2718_0_0v (by simp) n2718_0_0t3
private theorem n2718_0_0j5 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2718_0_0v (by simp) n2718_0_0t5
private theorem n2718_0_0j6 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2718_0_0v (fun _ => activeSpan124) n2718_0_0t6
private theorem n2718_0_0j7 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2718_0_0v (by simp) n2718_0_0t7
private theorem n2718_0_0j8 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2718_0_0v (by simp) n2718_0_0t8
private theorem n2718_0_0j9 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2718_0_0v (by simp) n2718_0_0t9
private theorem n2718_0_0j4 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2718_valid endpointValue2719_valid endpointPass2718_4
private theorem n2718_0_0j10 : SpanFeatureComponent (atomOwner ⟨2718,by decide⟩) 124 (⟨88191151,141557760,by decide,by decide⟩ : ℚ) (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2718_valid endpointValue2719_valid endpointPass2718_10
theorem atomReplay2718 : Numerics.SpanFeatureBounds (atomOwner ⟨2718,by decide⟩) (atomSpan ⟨2718,by decide⟩) (atomLeft ⟨2718,by decide⟩) (atomRight ⟨2718,by decide⟩) := by
  have hs : atomSpan ⟨2718,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2718,by decide⟩ = (⟨88191151,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2718,by decide⟩ = (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2718_0_0j0
  · exact n2718_0_0j1
  · exact n2718_0_0j2
  · exact n2718_0_0j3
  · exact n2718_0_0j4
  · exact n2718_0_0j5
  · exact n2718_0_0j6
  · exact n2718_0_0j7
  · exact n2718_0_0j8
  · exact n2718_0_0j9
  · exact n2718_0_0j10
private theorem n2719_0_0j0 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2719_0_0v (by simp) n2719_0_0t0
private theorem n2719_0_0j1 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2719_0_0v (by simp) n2719_0_0t1
private theorem n2719_0_0j2 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2719_0_0v (by simp) n2719_0_0t2
private theorem n2719_0_0j3 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2719_0_0v (by simp) n2719_0_0t3
private theorem n2719_0_0j5 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2719_0_0v (by simp) n2719_0_0t5
private theorem n2719_0_0j6 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2719_0_0v (fun _ => activeSpan124) n2719_0_0t6
private theorem n2719_0_0j7 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2719_0_0v (by simp) n2719_0_0t7
private theorem n2719_0_0j8 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2719_0_0v (by simp) n2719_0_0t8
private theorem n2719_0_0j9 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2719_0_0v (by simp) n2719_0_0t9
private theorem n2719_0_0j4 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2719_valid endpointValue2720_valid endpointPass2719_4
private theorem n2719_0_0j10 : SpanFeatureComponent (atomOwner ⟨2719,by decide⟩) 124 (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) (⟨5226303,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2719_valid endpointValue2720_valid endpointPass2719_10
theorem atomReplay2719 : Numerics.SpanFeatureBounds (atomOwner ⟨2719,by decide⟩) (atomSpan ⟨2719,by decide⟩) (atomLeft ⟨2719,by decide⟩) (atomRight ⟨2719,by decide⟩) := by
  have hs : atomSpan ⟨2719,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2719,by decide⟩ = (⟨28221602419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2719,by decide⟩ = (⟨5226303,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2719_0_0j0
  · exact n2719_0_0j1
  · exact n2719_0_0j2
  · exact n2719_0_0j3
  · exact n2719_0_0j4
  · exact n2719_0_0j5
  · exact n2719_0_0j6
  · exact n2719_0_0j7
  · exact n2719_0_0j8
  · exact n2719_0_0j9
  · exact n2719_0_0j10

theorem replayPart84 : CoversIndices AtomReplayed 2688 2720 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2688 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2688
  · intro h
    exact atomReplay2689
  · intro h
    exact atomReplay2690
  · intro h
    exact atomReplay2691
  · intro h
    exact atomReplay2692
  · intro h
    exact atomReplay2693
  · intro h
    exact atomReplay2694
  · intro h
    exact atomReplay2695
  · intro h
    exact atomReplay2696
  · intro h
    exact atomReplay2697
  · intro h
    exact atomReplay2698
  · intro h
    exact atomReplay2699
  · intro h
    exact atomReplay2700
  · intro h
    exact atomReplay2701
  · intro h
    exact atomReplay2702
  · intro h
    exact atomReplay2703
  · intro h
    exact atomReplay2704
  · intro h
    exact atomReplay2705
  · intro h
    exact atomReplay2706
  · intro h
    exact atomReplay2707
  · intro h
    exact atomReplay2708
  · intro h
    exact atomReplay2709
  · intro h
    exact atomReplay2710
  · intro h
    exact atomReplay2711
  · intro h
    exact atomReplay2712
  · intro h
    exact atomReplay2713
  · intro h
    exact atomReplay2714
  · intro h
    exact atomReplay2715
  · intro h
    exact atomReplay2716
  · intro h
    exact atomReplay2717
  · intro h
    exact atomReplay2718
  · intro h
    exact atomReplay2719
end Frankl.CertificateFeature
