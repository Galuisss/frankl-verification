import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part103
import Frankl.CertificateFeatureReplay.Part101
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3296_0_0j0 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3296_0_0v (by simp) n3296_0_0t0
private theorem n3296_0_0j1 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3296_0_0v (by simp) n3296_0_0t1
private theorem n3296_0_0j2 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3296_0_0v (by simp) n3296_0_0t2
private theorem n3296_0_0j3 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3296_0_0v (by simp) n3296_0_0t3
private theorem n3296_0_0j5 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3296_0_0v (by simp) n3296_0_0t5
private theorem n3296_0_0j6 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3296_0_0v (fun _ => activeSpan125) n3296_0_0t6
private theorem n3296_0_0j7 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3296_0_0v (by simp) n3296_0_0t7
private theorem n3296_0_0j8 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3296_0_0v (by simp) n3296_0_0t8
private theorem n3296_0_0j9 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3296_0_0v (by simp) n3296_0_0t9
private theorem n3296_0_0j4 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3296_valid endpointValue3297_valid endpointPass3296_4
private theorem n3296_0_0j10 : SpanFeatureComponent (atomOwner ⟨3296,by decide⟩) 125 (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) (⟨142048985,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3296_valid endpointValue3297_valid endpointPass3296_10
theorem atomReplay3296 : Numerics.SpanFeatureBounds (atomOwner ⟨3296,by decide⟩) (atomSpan ⟨3296,by decide⟩) (atomLeft ⟨3296,by decide⟩) (atomRight ⟨3296,by decide⟩) := by
  have hs : atomSpan ⟨3296,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3296,by decide⟩ = (⟨28409358203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3296,by decide⟩ = (⟨142048985,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3296_0_0j0
  · exact n3296_0_0j1
  · exact n3296_0_0j2
  · exact n3296_0_0j3
  · exact n3296_0_0j4
  · exact n3296_0_0j5
  · exact n3296_0_0j6
  · exact n3296_0_0j7
  · exact n3296_0_0j8
  · exact n3296_0_0j9
  · exact n3296_0_0j10
private theorem n3297_0_0j0 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3297_0_0v (by simp) n3297_0_0t0
private theorem n3297_0_0j1 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3297_0_0v (by simp) n3297_0_0t1
private theorem n3297_0_0j2 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3297_0_0v (by simp) n3297_0_0t2
private theorem n3297_0_0j3 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3297_0_0v (by simp) n3297_0_0t3
private theorem n3297_0_0j5 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3297_0_0v (by simp) n3297_0_0t5
private theorem n3297_0_0j6 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3297_0_0v (fun _ => activeSpan125) n3297_0_0t6
private theorem n3297_0_0j7 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3297_0_0v (by simp) n3297_0_0t7
private theorem n3297_0_0j8 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3297_0_0v (by simp) n3297_0_0t8
private theorem n3297_0_0j9 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3297_0_0v (by simp) n3297_0_0t9
private theorem n3297_0_0j4 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3297_valid endpointValue3298_valid endpointPass3297_4
private theorem n3297_0_0j10 : SpanFeatureComponent (atomOwner ⟨3297,by decide⟩) 125 (⟨142048985,226492416,by decide,by decide⟩ : ℚ) (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3297_valid endpointValue3298_valid endpointPass3297_10
theorem atomReplay3297 : Numerics.SpanFeatureBounds (atomOwner ⟨3297,by decide⟩) (atomSpan ⟨3297,by decide⟩) (atomLeft ⟨3297,by decide⟩) (atomRight ⟨3297,by decide⟩) := by
  have hs : atomSpan ⟨3297,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3297,by decide⟩ = (⟨142048985,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3297,by decide⟩ = (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3297_0_0j0
  · exact n3297_0_0j1
  · exact n3297_0_0j2
  · exact n3297_0_0j3
  · exact n3297_0_0j4
  · exact n3297_0_0j5
  · exact n3297_0_0j6
  · exact n3297_0_0j7
  · exact n3297_0_0j8
  · exact n3297_0_0j9
  · exact n3297_0_0j10
private theorem n3298_0_0j0 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3298_0_0v (by simp) n3298_0_0t0
private theorem n3298_0_0j1 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3298_0_0v (by simp) n3298_0_0t1
private theorem n3298_0_0j2 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3298_0_0v (by simp) n3298_0_0t2
private theorem n3298_0_0j3 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3298_0_0v (by simp) n3298_0_0t3
private theorem n3298_0_0j5 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3298_0_0v (by simp) n3298_0_0t5
private theorem n3298_0_0j6 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3298_0_0v (fun _ => activeSpan125) n3298_0_0t6
private theorem n3298_0_0j7 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3298_0_0v (by simp) n3298_0_0t7
private theorem n3298_0_0j8 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3298_0_0v (by simp) n3298_0_0t8
private theorem n3298_0_0j9 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3298_0_0v (by simp) n3298_0_0t9
private theorem n3298_0_0j4 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3298_valid endpointValue3299_valid endpointPass3298_4
private theorem n3298_0_0j10 : SpanFeatureComponent (atomOwner ⟨3298,by decide⟩) 125 (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) (⟨34681,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3298_valid endpointValue3299_valid endpointPass3298_10
theorem atomReplay3298 : Numerics.SpanFeatureBounds (atomOwner ⟨3298,by decide⟩) (atomSpan ⟨3298,by decide⟩) (atomLeft ⟨3298,by decide⟩) (atomRight ⟨3298,by decide⟩) := by
  have hs : atomSpan ⟨3298,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3298,by decide⟩ = (⟨1052230963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3298,by decide⟩ = (⟨34681,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3298_0_0j0
  · exact n3298_0_0j1
  · exact n3298_0_0j2
  · exact n3298_0_0j3
  · exact n3298_0_0j4
  · exact n3298_0_0j5
  · exact n3298_0_0j6
  · exact n3298_0_0j7
  · exact n3298_0_0j8
  · exact n3298_0_0j9
  · exact n3298_0_0j10
private theorem n3299_0_0j0 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3299_0_0v (by simp) n3299_0_0t0
private theorem n3299_0_0j1 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3299_0_0v (by simp) n3299_0_0t1
private theorem n3299_0_0j2 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3299_0_0v (by simp) n3299_0_0t2
private theorem n3299_0_0j3 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3299_0_0v (by simp) n3299_0_0t3
private theorem n3299_0_0j5 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3299_0_0v (by simp) n3299_0_0t5
private theorem n3299_0_0j6 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3299_0_0v (fun _ => activeSpan125) n3299_0_0t6
private theorem n3299_0_0j7 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3299_0_0v (by simp) n3299_0_0t7
private theorem n3299_0_0j8 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3299_0_0v (by simp) n3299_0_0t8
private theorem n3299_0_0j9 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3299_0_0v (by simp) n3299_0_0t9
private theorem n3299_0_0j4 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3299_valid endpointValue3300_valid endpointPass3299_4
private theorem n3299_0_0j10 : SpanFeatureComponent (atomOwner ⟨3299,by decide⟩) 125 (⟨34681,55296,by decide,by decide⟩ : ℚ) (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3299_valid endpointValue3300_valid endpointPass3299_10
theorem atomReplay3299 : Numerics.SpanFeatureBounds (atomOwner ⟨3299,by decide⟩) (atomSpan ⟨3299,by decide⟩) (atomLeft ⟨3299,by decide⟩) (atomRight ⟨3299,by decide⟩) := by
  have hs : atomSpan ⟨3299,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3299,by decide⟩ = (⟨34681,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3299,by decide⟩ = (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3299_0_0j0
  · exact n3299_0_0j1
  · exact n3299_0_0j2
  · exact n3299_0_0j3
  · exact n3299_0_0j4
  · exact n3299_0_0j5
  · exact n3299_0_0j6
  · exact n3299_0_0j7
  · exact n3299_0_0j8
  · exact n3299_0_0j9
  · exact n3299_0_0j10
private theorem n3300_0_0j0 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3300_0_0v (by simp) n3300_0_0t0
private theorem n3300_0_0j1 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3300_0_0v (by simp) n3300_0_0t1
private theorem n3300_0_0j2 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3300_0_0v (by simp) n3300_0_0t2
private theorem n3300_0_0j3 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3300_0_0v (by simp) n3300_0_0t3
private theorem n3300_0_0j5 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3300_0_0v (by simp) n3300_0_0t5
private theorem n3300_0_0j6 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3300_0_0v (fun _ => activeSpan125) n3300_0_0t6
private theorem n3300_0_0j7 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3300_0_0v (by simp) n3300_0_0t7
private theorem n3300_0_0j8 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3300_0_0v (by simp) n3300_0_0t8
private theorem n3300_0_0j9 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3300_0_0v (by simp) n3300_0_0t9
private theorem n3300_0_0j4 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3300_valid endpointValue3301_valid endpointPass3300_4
private theorem n3300_0_0j10 : SpanFeatureComponent (atomOwner ⟨3300,by decide⟩) 125 (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) (⟨131534973,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3300_valid endpointValue3301_valid endpointPass3300_10
theorem atomReplay3300 : Numerics.SpanFeatureBounds (atomOwner ⟨3300,by decide⟩) (atomSpan ⟨3300,by decide⟩) (atomLeft ⟨3300,by decide⟩) (atomRight ⟨3300,by decide⟩) := by
  have hs : atomSpan ⟨3300,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3300,by decide⟩ = (⟨28411114591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3300,by decide⟩ = (⟨131534973,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3300_0_0j0
  · exact n3300_0_0j1
  · exact n3300_0_0j2
  · exact n3300_0_0j3
  · exact n3300_0_0j4
  · exact n3300_0_0j5
  · exact n3300_0_0j6
  · exact n3300_0_0j7
  · exact n3300_0_0j8
  · exact n3300_0_0j9
  · exact n3300_0_0j10
private theorem n3301_0_0j0 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3301_0_0v (by simp) n3301_0_0t0
private theorem n3301_0_0j1 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3301_0_0v (by simp) n3301_0_0t1
private theorem n3301_0_0j2 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3301_0_0v (by simp) n3301_0_0t2
private theorem n3301_0_0j3 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3301_0_0v (by simp) n3301_0_0t3
private theorem n3301_0_0j5 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3301_0_0v (by simp) n3301_0_0t5
private theorem n3301_0_0j6 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3301_0_0v (fun _ => activeSpan125) n3301_0_0t6
private theorem n3301_0_0j7 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3301_0_0v (by simp) n3301_0_0t7
private theorem n3301_0_0j8 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3301_0_0v (by simp) n3301_0_0t8
private theorem n3301_0_0j9 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3301_0_0v (by simp) n3301_0_0t9
private theorem n3301_0_0j4 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3301_valid endpointValue3302_valid endpointPass3301_4
private theorem n3301_0_0j10 : SpanFeatureComponent (atomOwner ⟨3301,by decide⟩) 125 (⟨131534973,209715200,by decide,by decide⟩ : ℚ) (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3301_valid endpointValue3302_valid endpointPass3301_10
theorem atomReplay3301 : Numerics.SpanFeatureBounds (atomOwner ⟨3301,by decide⟩) (atomSpan ⟨3301,by decide⟩) (atomLeft ⟨3301,by decide⟩) (atomRight ⟨3301,by decide⟩) := by
  have hs : atomSpan ⟨3301,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3301,by decide⟩ = (⟨131534973,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3301,by decide⟩ = (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3301_0_0j0
  · exact n3301_0_0j1
  · exact n3301_0_0j2
  · exact n3301_0_0j3
  · exact n3301_0_0j4
  · exact n3301_0_0j5
  · exact n3301_0_0j6
  · exact n3301_0_0j7
  · exact n3301_0_0j8
  · exact n3301_0_0j9
  · exact n3301_0_0j10
private theorem n3302_0_0j0 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3302_0_0v (by simp) n3302_0_0t0
private theorem n3302_0_0j1 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3302_0_0v (by simp) n3302_0_0t1
private theorem n3302_0_0j2 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3302_0_0v (by simp) n3302_0_0t2
private theorem n3302_0_0j3 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3302_0_0v (by simp) n3302_0_0t3
private theorem n3302_0_0j5 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3302_0_0v (by simp) n3302_0_0t5
private theorem n3302_0_0j6 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3302_0_0v (fun _ => activeSpan125) n3302_0_0t6
private theorem n3302_0_0j7 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3302_0_0v (by simp) n3302_0_0t7
private theorem n3302_0_0j8 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3302_0_0v (by simp) n3302_0_0t8
private theorem n3302_0_0j9 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3302_0_0v (by simp) n3302_0_0t9
private theorem n3302_0_0j4 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3302_valid endpointValue3303_valid endpointPass3302_4
private theorem n3302_0_0j10 : SpanFeatureComponent (atomOwner ⟨3302,by decide⟩) 125 (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) (⟨443944279,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3302_valid endpointValue3303_valid endpointPass3302_10
theorem atomReplay3302 : Numerics.SpanFeatureBounds (atomOwner ⟨3302,by decide⟩) (atomSpan ⟨3302,by decide⟩) (atomLeft ⟨3302,by decide⟩) (atomRight ⟨3302,by decide⟩) := by
  have hs : atomSpan ⟨3302,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3302,by decide⟩ = (⟨1136479757,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3302,by decide⟩ = (⟨443944279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3302_0_0j0
  · exact n3302_0_0j1
  · exact n3302_0_0j2
  · exact n3302_0_0j3
  · exact n3302_0_0j4
  · exact n3302_0_0j5
  · exact n3302_0_0j6
  · exact n3302_0_0j7
  · exact n3302_0_0j8
  · exact n3302_0_0j9
  · exact n3302_0_0j10
private theorem n3303_0_0j0 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3303_0_0v (by simp) n3303_0_0t0
private theorem n3303_0_0j1 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3303_0_0v (by simp) n3303_0_0t1
private theorem n3303_0_0j2 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3303_0_0v (by simp) n3303_0_0t2
private theorem n3303_0_0j3 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3303_0_0v (by simp) n3303_0_0t3
private theorem n3303_0_0j5 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3303_0_0v (by simp) n3303_0_0t5
private theorem n3303_0_0j6 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3303_0_0v (fun _ => activeSpan125) n3303_0_0t6
private theorem n3303_0_0j7 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3303_0_0v (by simp) n3303_0_0t7
private theorem n3303_0_0j8 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3303_0_0v (by simp) n3303_0_0t8
private theorem n3303_0_0j9 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3303_0_0v (by simp) n3303_0_0t9
private theorem n3303_0_0j4 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3303_valid endpointValue3304_valid endpointPass3303_4
private theorem n3303_0_0j10 : SpanFeatureComponent (atomOwner ⟨3303,by decide⟩) 125 (⟨443944279,707788800,by decide,by decide⟩ : ℚ) (⟨210465733,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3303_valid endpointValue3304_valid endpointPass3303_10
theorem atomReplay3303 : Numerics.SpanFeatureBounds (atomOwner ⟨3303,by decide⟩) (atomSpan ⟨3303,by decide⟩) (atomLeft ⟨3303,by decide⟩) (atomRight ⟨3303,by decide⟩) := by
  have hs : atomSpan ⟨3303,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3303,by decide⟩ = (⟨443944279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3303,by decide⟩ = (⟨210465733,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3303_0_0j0
  · exact n3303_0_0j1
  · exact n3303_0_0j2
  · exact n3303_0_0j3
  · exact n3303_0_0j4
  · exact n3303_0_0j5
  · exact n3303_0_0j6
  · exact n3303_0_0j7
  · exact n3303_0_0j8
  · exact n3303_0_0j9
  · exact n3303_0_0j10
private theorem n3304_0_0j0 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3304_0_0v (by simp) n3304_0_0t0
private theorem n3304_0_0j1 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3304_0_0v (by simp) n3304_0_0t1
private theorem n3304_0_0j2 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3304_0_0v (by simp) n3304_0_0t2
private theorem n3304_0_0j3 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3304_0_0v (by simp) n3304_0_0t3
private theorem n3304_0_0j5 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3304_0_0v (by simp) n3304_0_0t5
private theorem n3304_0_0j6 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3304_0_0v (fun _ => activeSpan125) n3304_0_0t6
private theorem n3304_0_0j7 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3304_0_0v (by simp) n3304_0_0t7
private theorem n3304_0_0j8 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3304_0_0v (by simp) n3304_0_0t8
private theorem n3304_0_0j9 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3304_0_0v (by simp) n3304_0_0t9
private theorem n3304_0_0j4 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3304_valid endpointValue3305_valid endpointPass3304_4
private theorem n3304_0_0j10 : SpanFeatureComponent (atomOwner ⟨3304,by decide⟩) 125 (⟨210465733,335544320,by decide,by decide⟩ : ℚ) (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3304_valid endpointValue3305_valid endpointPass3304_10
theorem atomReplay3304 : Numerics.SpanFeatureBounds (atomOwner ⟨3304,by decide⟩) (atomSpan ⟨3304,by decide⟩) (atomLeft ⟨3304,by decide⟩) (atomRight ⟨3304,by decide⟩) := by
  have hs : atomSpan ⟨3304,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3304,by decide⟩ = (⟨210465733,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3304,by decide⟩ = (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3304_0_0j0
  · exact n3304_0_0j1
  · exact n3304_0_0j2
  · exact n3304_0_0j3
  · exact n3304_0_0j4
  · exact n3304_0_0j5
  · exact n3304_0_0j6
  · exact n3304_0_0j7
  · exact n3304_0_0j8
  · exact n3304_0_0j9
  · exact n3304_0_0j10
private theorem n3305_0_0j0 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3305_0_0v (by simp) n3305_0_0t0
private theorem n3305_0_0j1 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3305_0_0v (by simp) n3305_0_0t1
private theorem n3305_0_0j2 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3305_0_0v (by simp) n3305_0_0t2
private theorem n3305_0_0j3 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3305_0_0v (by simp) n3305_0_0t3
private theorem n3305_0_0j5 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3305_0_0v (by simp) n3305_0_0t5
private theorem n3305_0_0j6 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3305_0_0v (fun _ => activeSpan125) n3305_0_0t6
private theorem n3305_0_0j7 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3305_0_0v (by simp) n3305_0_0t7
private theorem n3305_0_0j8 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3305_0_0v (by simp) n3305_0_0t8
private theorem n3305_0_0j9 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3305_0_0v (by simp) n3305_0_0t9
private theorem n3305_0_0j4 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3305_valid endpointValue3306_valid endpointPass3305_4
private theorem n3305_0_0j10 : SpanFeatureComponent (atomOwner ⟨3305,by decide⟩) 125 (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3305_valid endpointValue3306_valid endpointPass3305_10
theorem atomReplay3305 : Numerics.SpanFeatureBounds (atomOwner ⟨3305,by decide⟩) (atomSpan ⟨3305,by decide⟩) (atomLeft ⟨3305,by decide⟩) (atomRight ⟨3305,by decide⟩) := by
  have hs : atomSpan ⟨3305,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3305,by decide⟩ = (⟨3551664277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3305,by decide⟩ = (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3305_0_0j0
  · exact n3305_0_0j1
  · exact n3305_0_0j2
  · exact n3305_0_0j3
  · exact n3305_0_0j4
  · exact n3305_0_0j5
  · exact n3305_0_0j6
  · exact n3305_0_0j7
  · exact n3305_0_0j8
  · exact n3305_0_0j9
  · exact n3305_0_0j10
private theorem n3306_0_0j0 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3306_0_0v (by simp) n3306_0_0t0
private theorem n3306_0_0j1 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3306_0_0v (by simp) n3306_0_0t1
private theorem n3306_0_0j2 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3306_0_0v (by simp) n3306_0_0t2
private theorem n3306_0_0j3 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3306_0_0v (by simp) n3306_0_0t3
private theorem n3306_0_0j5 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3306_0_0v (by simp) n3306_0_0t5
private theorem n3306_0_0j6 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3306_0_0v (fun _ => activeSpan125) n3306_0_0t6
private theorem n3306_0_0j7 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3306_0_0v (by simp) n3306_0_0t7
private theorem n3306_0_0j8 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3306_0_0v (by simp) n3306_0_0t8
private theorem n3306_0_0j9 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3306_0_0v (by simp) n3306_0_0t9
private theorem n3306_0_0j4 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3306_valid endpointValue3307_valid endpointPass3306_4
private theorem n3306_0_0j10 : SpanFeatureComponent (atomOwner ⟨3306,by decide⟩) 125 (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) (⟨82217,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3306_valid endpointValue3307_valid endpointPass3306_10
theorem atomReplay3306 : Numerics.SpanFeatureBounds (atomOwner ⟨3306,by decide⟩) (atomSpan ⟨3306,by decide⟩) (atomLeft ⟨3306,by decide⟩) (atomRight ⟨3306,by decide⟩) := by
  have hs : atomSpan ⟨3306,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3306,by decide⟩ = (⟨28413754633,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3306,by decide⟩ = (⟨82217,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3306_0_0j0
  · exact n3306_0_0j1
  · exact n3306_0_0j2
  · exact n3306_0_0j3
  · exact n3306_0_0j4
  · exact n3306_0_0j5
  · exact n3306_0_0j6
  · exact n3306_0_0j7
  · exact n3306_0_0j8
  · exact n3306_0_0j9
  · exact n3306_0_0j10
private theorem n3307_0_0j0 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3307_0_0v (by simp) n3307_0_0t0
private theorem n3307_0_0j1 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3307_0_0v (by simp) n3307_0_0t1
private theorem n3307_0_0j2 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3307_0_0v (by simp) n3307_0_0t2
private theorem n3307_0_0j3 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3307_0_0v (by simp) n3307_0_0t3
private theorem n3307_0_0j5 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3307_0_0v (by simp) n3307_0_0t5
private theorem n3307_0_0j6 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3307_0_0v (fun _ => activeSpan125) n3307_0_0t6
private theorem n3307_0_0j7 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3307_0_0v (by simp) n3307_0_0t7
private theorem n3307_0_0j8 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3307_0_0v (by simp) n3307_0_0t8
private theorem n3307_0_0j9 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3307_0_0v (by simp) n3307_0_0t9
private theorem n3307_0_0j4 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3307_valid endpointValue3308_valid endpointPass3307_4
private theorem n3307_0_0j10 : SpanFeatureComponent (atomOwner ⟨3307,by decide⟩) 125 (⟨82217,131072,by decide,by decide⟩ : ℚ) (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3307_valid endpointValue3308_valid endpointPass3307_10
theorem atomReplay3307 : Numerics.SpanFeatureBounds (atomOwner ⟨3307,by decide⟩) (atomSpan ⟨3307,by decide⟩) (atomLeft ⟨3307,by decide⟩) (atomRight ⟨3307,by decide⟩) := by
  have hs : atomSpan ⟨3307,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3307,by decide⟩ = (⟨82217,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3307,by decide⟩ = (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3307_0_0j0
  · exact n3307_0_0j1
  · exact n3307_0_0j2
  · exact n3307_0_0j3
  · exact n3307_0_0j4
  · exact n3307_0_0j5
  · exact n3307_0_0j6
  · exact n3307_0_0j7
  · exact n3307_0_0j8
  · exact n3307_0_0j9
  · exact n3307_0_0j10
private theorem n3308_0_0j0 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3308_0_0v (by simp) n3308_0_0t0
private theorem n3308_0_0j1 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3308_0_0v (by simp) n3308_0_0t1
private theorem n3308_0_0j2 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3308_0_0v (by simp) n3308_0_0t2
private theorem n3308_0_0j3 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3308_0_0v (by simp) n3308_0_0t3
private theorem n3308_0_0j5 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3308_0_0v (by simp) n3308_0_0t5
private theorem n3308_0_0j6 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3308_0_0v (fun _ => activeSpan125) n3308_0_0t6
private theorem n3308_0_0j7 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3308_0_0v (by simp) n3308_0_0t7
private theorem n3308_0_0j8 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3308_0_0v (by simp) n3308_0_0t8
private theorem n3308_0_0j9 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3308_0_0v (by simp) n3308_0_0t9
private theorem n3308_0_0j4 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3308_valid endpointValue3309_valid endpointPass3308_4
private theorem n3308_0_0j10 : SpanFeatureComponent (atomOwner ⟨3308,by decide⟩) 125 (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3308_valid endpointValue3309_valid endpointPass3308_10
theorem atomReplay3308 : Numerics.SpanFeatureBounds (atomOwner ⟨3308,by decide⟩) (atomSpan ⟨3308,by decide⟩) (atomLeft ⟨3308,by decide⟩) (atomRight ⟨3308,by decide⟩) := by
  have hs : atomSpan ⟨3308,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3308,by decide⟩ = (⟨28414635911,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3308,by decide⟩ = (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3308_0_0j0
  · exact n3308_0_0j1
  · exact n3308_0_0j2
  · exact n3308_0_0j3
  · exact n3308_0_0j4
  · exact n3308_0_0j5
  · exact n3308_0_0j6
  · exact n3308_0_0j7
  · exact n3308_0_0j8
  · exact n3308_0_0j9
  · exact n3308_0_0j10
private theorem n3309_0_0j0 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3309_0_0v (by simp) n3309_0_0t0
private theorem n3309_0_0j1 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3309_0_0v (by simp) n3309_0_0t1
private theorem n3309_0_0j2 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3309_0_0v (by simp) n3309_0_0t2
private theorem n3309_0_0j3 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3309_0_0v (by simp) n3309_0_0t3
private theorem n3309_0_0j5 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3309_0_0v (by simp) n3309_0_0t5
private theorem n3309_0_0j6 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3309_0_0v (fun _ => activeSpan125) n3309_0_0t6
private theorem n3309_0_0j7 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3309_0_0v (by simp) n3309_0_0t7
private theorem n3309_0_0j8 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3309_0_0v (by simp) n3309_0_0t8
private theorem n3309_0_0j9 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3309_0_0v (by simp) n3309_0_0t9
private theorem n3309_0_0j4 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3309_valid endpointValue3310_valid endpointPass3309_4
private theorem n3309_0_0j10 : SpanFeatureComponent (atomOwner ⟨3309,by decide⟩) 125 (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3309_valid endpointValue3310_valid endpointPass3309_10
theorem atomReplay3309 : Numerics.SpanFeatureBounds (atomOwner ⟨3309,by decide⟩) (atomSpan ⟨3309,by decide⟩) (atomLeft ⟨3309,by decide⟩) (atomRight ⟨3309,by decide⟩) := by
  have hs : atomSpan ⟨3309,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3309,by decide⟩ = (⟨710376919,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3309,by decide⟩ = (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3309_0_0j0
  · exact n3309_0_0j1
  · exact n3309_0_0j2
  · exact n3309_0_0j3
  · exact n3309_0_0j4
  · exact n3309_0_0j5
  · exact n3309_0_0j6
  · exact n3309_0_0j7
  · exact n3309_0_0j8
  · exact n3309_0_0j9
  · exact n3309_0_0j10
private theorem n3310_0_0j0 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3310_0_0v (by simp) n3310_0_0t0
private theorem n3310_0_0j1 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3310_0_0v (by simp) n3310_0_0t1
private theorem n3310_0_0j2 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3310_0_0v (by simp) n3310_0_0t2
private theorem n3310_0_0j3 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3310_0_0v (by simp) n3310_0_0t3
private theorem n3310_0_0j5 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3310_0_0v (by simp) n3310_0_0t5
private theorem n3310_0_0j6 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3310_0_0v (fun _ => activeSpan125) n3310_0_0t6
private theorem n3310_0_0j7 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3310_0_0v (by simp) n3310_0_0t7
private theorem n3310_0_0j8 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3310_0_0v (by simp) n3310_0_0t8
private theorem n3310_0_0j9 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3310_0_0v (by simp) n3310_0_0t9
private theorem n3310_0_0j4 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3310_valid endpointValue3311_valid endpointPass3310_4
private theorem n3310_0_0j10 : SpanFeatureComponent (atomOwner ⟨3310,by decide⟩) 125 (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) (⟨443999357,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3310_valid endpointValue3311_valid endpointPass3310_10
theorem atomReplay3310 : Numerics.SpanFeatureBounds (atomOwner ⟨3310,by decide⟩) (atomSpan ⟨3310,by decide⟩) (atomLeft ⟨3310,by decide⟩) (atomRight ⟨3310,by decide⟩) := by
  have hs : atomSpan ⟨3310,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3310,by decide⟩ = (⟨1052426583,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3310,by decide⟩ = (⟨443999357,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3310_0_0j0
  · exact n3310_0_0j1
  · exact n3310_0_0j2
  · exact n3310_0_0j3
  · exact n3310_0_0j4
  · exact n3310_0_0j5
  · exact n3310_0_0j6
  · exact n3310_0_0j7
  · exact n3310_0_0j8
  · exact n3310_0_0j9
  · exact n3310_0_0j10
private theorem n3311_0_0j0 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3311_0_0v (by simp) n3311_0_0t0
private theorem n3311_0_0j1 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3311_0_0v (by simp) n3311_0_0t1
private theorem n3311_0_0j2 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3311_0_0v (by simp) n3311_0_0t2
private theorem n3311_0_0j3 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3311_0_0v (by simp) n3311_0_0t3
private theorem n3311_0_0j5 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3311_0_0v (by simp) n3311_0_0t5
private theorem n3311_0_0j6 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3311_0_0v (fun _ => activeSpan125) n3311_0_0t6
private theorem n3311_0_0j7 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3311_0_0v (by simp) n3311_0_0t7
private theorem n3311_0_0j8 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3311_0_0v (by simp) n3311_0_0t8
private theorem n3311_0_0j9 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3311_0_0v (by simp) n3311_0_0t9
private theorem n3311_0_0j4 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3311_valid endpointValue3312_valid endpointPass3311_4
private theorem n3311_0_0j10 : SpanFeatureComponent (atomOwner ⟨3311,by decide⟩) 125 (⟨443999357,707788800,by decide,by decide⟩ : ℚ) (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3311_valid endpointValue3312_valid endpointPass3311_10
theorem atomReplay3311 : Numerics.SpanFeatureBounds (atomOwner ⟨3311,by decide⟩) (atomSpan ⟨3311,by decide⟩) (atomLeft ⟨3311,by decide⟩) (atomRight ⟨3311,by decide⟩) := by
  have hs : atomSpan ⟨3311,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3311,by decide⟩ = (⟨443999357,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3311,by decide⟩ = (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3311_0_0j0
  · exact n3311_0_0j1
  · exact n3311_0_0j2
  · exact n3311_0_0j3
  · exact n3311_0_0j4
  · exact n3311_0_0j5
  · exact n3311_0_0j6
  · exact n3311_0_0j7
  · exact n3311_0_0j8
  · exact n3311_0_0j9
  · exact n3311_0_0j10
private theorem n3312_0_0j0 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3312_0_0v (by simp) n3312_0_0t0
private theorem n3312_0_0j1 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3312_0_0v (by simp) n3312_0_0t1
private theorem n3312_0_0j2 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3312_0_0v (by simp) n3312_0_0t2
private theorem n3312_0_0j3 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3312_0_0v (by simp) n3312_0_0t3
private theorem n3312_0_0j5 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3312_0_0v (by simp) n3312_0_0t5
private theorem n3312_0_0j6 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3312_0_0v (fun _ => activeSpan125) n3312_0_0t6
private theorem n3312_0_0j7 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3312_0_0v (by simp) n3312_0_0t7
private theorem n3312_0_0j8 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3312_0_0v (by simp) n3312_0_0t8
private theorem n3312_0_0j9 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3312_0_0v (by simp) n3312_0_0t9
private theorem n3312_0_0j4 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3312_valid endpointValue3313_valid endpointPass3312_4
private theorem n3312_0_0j10 : SpanFeatureComponent (atomOwner ⟨3312,by decide⟩) 125 (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) (⟨131559451,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3312_valid endpointValue3313_valid endpointPass3312_10
theorem atomReplay3312 : Numerics.SpanFeatureBounds (atomOwner ⟨3312,by decide⟩) (atomSpan ⟨3312,by decide⟩) (atomLeft ⟨3312,by decide⟩) (atomRight ⟨3312,by decide⟩) := by
  have hs : atomSpan ⟨3312,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3312,by decide⟩ = (⟨1136656003,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3312,by decide⟩ = (⟨131559451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3312_0_0j0
  · exact n3312_0_0j1
  · exact n3312_0_0j2
  · exact n3312_0_0j3
  · exact n3312_0_0j4
  · exact n3312_0_0j5
  · exact n3312_0_0j6
  · exact n3312_0_0j7
  · exact n3312_0_0j8
  · exact n3312_0_0j9
  · exact n3312_0_0j10
private theorem n3313_0_0j0 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3313_0_0v (by simp) n3313_0_0t0
private theorem n3313_0_0j1 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3313_0_0v (by simp) n3313_0_0t1
private theorem n3313_0_0j2 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3313_0_0v (by simp) n3313_0_0t2
private theorem n3313_0_0j3 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3313_0_0v (by simp) n3313_0_0t3
private theorem n3313_0_0j5 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3313_0_0v (by simp) n3313_0_0t5
private theorem n3313_0_0j6 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3313_0_0v (fun _ => activeSpan125) n3313_0_0t6
private theorem n3313_0_0j7 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3313_0_0v (by simp) n3313_0_0t7
private theorem n3313_0_0j8 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3313_0_0v (by simp) n3313_0_0t8
private theorem n3313_0_0j9 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3313_0_0v (by simp) n3313_0_0t9
private theorem n3313_0_0j4 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3313_valid endpointValue3314_valid endpointPass3313_4
private theorem n3313_0_0j10 : SpanFeatureComponent (atomOwner ⟨3313,by decide⟩) 125 (⟨131559451,209715200,by decide,by decide⟩ : ℚ) (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3313_valid endpointValue3314_valid endpointPass3313_10
theorem atomReplay3313 : Numerics.SpanFeatureBounds (atomOwner ⟨3313,by decide⟩) (atomSpan ⟨3313,by decide⟩) (atomLeft ⟨3313,by decide⟩) (atomRight ⟨3313,by decide⟩) := by
  have hs : atomSpan ⟨3313,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3313,by decide⟩ = (⟨131559451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3313,by decide⟩ = (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3313_0_0j0
  · exact n3313_0_0j1
  · exact n3313_0_0j2
  · exact n3313_0_0j3
  · exact n3313_0_0j4
  · exact n3313_0_0j5
  · exact n3313_0_0j6
  · exact n3313_0_0j7
  · exact n3313_0_0j8
  · exact n3313_0_0j9
  · exact n3313_0_0j10
private theorem n3314_0_0j0 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3314_0_0v (by simp) n3314_0_0t0
private theorem n3314_0_0j1 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3314_0_0v (by simp) n3314_0_0t1
private theorem n3314_0_0j2 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3314_0_0v (by simp) n3314_0_0t2
private theorem n3314_0_0j3 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3314_0_0v (by simp) n3314_0_0t3
private theorem n3314_0_0j5 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3314_0_0v (by simp) n3314_0_0t5
private theorem n3314_0_0j6 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3314_0_0v (fun _ => activeSpan125) n3314_0_0t6
private theorem n3314_0_0j7 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3314_0_0v (by simp) n3314_0_0t7
private theorem n3314_0_0j8 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3314_0_0v (by simp) n3314_0_0t8
private theorem n3314_0_0j9 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3314_0_0v (by simp) n3314_0_0t9
private theorem n3314_0_0j4 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3314_valid endpointValue3315_valid endpointPass3314_4
private theorem n3314_0_0j10 : SpanFeatureComponent (atomOwner ⟨3314,by decide⟩) 125 (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) (⟨6937921,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3314_valid endpointValue3315_valid endpointPass3314_10
theorem atomReplay3314 : Numerics.SpanFeatureBounds (atomOwner ⟨3314,by decide⟩) (atomSpan ⟨3314,by decide⟩) (atomLeft ⟨3314,by decide⟩) (atomRight ⟨3314,by decide⟩) := by
  have hs : atomSpan ⟨3314,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3314,by decide⟩ = (⟨5683456573,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3314,by decide⟩ = (⟨6937921,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3314_0_0j0
  · exact n3314_0_0j1
  · exact n3314_0_0j2
  · exact n3314_0_0j3
  · exact n3314_0_0j4
  · exact n3314_0_0j5
  · exact n3314_0_0j6
  · exact n3314_0_0j7
  · exact n3314_0_0j8
  · exact n3314_0_0j9
  · exact n3314_0_0j10
private theorem n3315_0_0j0 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3315_0_0v (by simp) n3315_0_0t0
private theorem n3315_0_0j1 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3315_0_0v (by simp) n3315_0_0t1
private theorem n3315_0_0j2 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3315_0_0v (by simp) n3315_0_0t2
private theorem n3315_0_0j3 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3315_0_0v (by simp) n3315_0_0t3
private theorem n3315_0_0j5 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3315_0_0v (by simp) n3315_0_0t5
private theorem n3315_0_0j6 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3315_0_0v (fun _ => activeSpan125) n3315_0_0t6
private theorem n3315_0_0j7 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3315_0_0v (by simp) n3315_0_0t7
private theorem n3315_0_0j8 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3315_0_0v (by simp) n3315_0_0t8
private theorem n3315_0_0j9 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3315_0_0v (by simp) n3315_0_0t9
private theorem n3315_0_0j4 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3315_valid endpointValue3316_valid endpointPass3315_4
private theorem n3315_0_0j10 : SpanFeatureComponent (atomOwner ⟨3315,by decide⟩) 125 (⟨6937921,11059200,by decide,by decide⟩ : ℚ) (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3315_valid endpointValue3316_valid endpointPass3315_10
theorem atomReplay3315 : Numerics.SpanFeatureBounds (atomOwner ⟨3315,by decide⟩) (atomSpan ⟨3315,by decide⟩) (atomLeft ⟨3315,by decide⟩) (atomRight ⟨3315,by decide⟩) := by
  have hs : atomSpan ⟨3315,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3315,by decide⟩ = (⟨6937921,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3315,by decide⟩ = (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3315_0_0j0
  · exact n3315_0_0j1
  · exact n3315_0_0j2
  · exact n3315_0_0j3
  · exact n3315_0_0j4
  · exact n3315_0_0j5
  · exact n3315_0_0j6
  · exact n3315_0_0j7
  · exact n3315_0_0j8
  · exact n3315_0_0j9
  · exact n3315_0_0j10
private theorem n3316_0_0j0 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3316_0_0v (by simp) n3316_0_0t0
private theorem n3316_0_0j1 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3316_0_0v (by simp) n3316_0_0t1
private theorem n3316_0_0j2 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3316_0_0v (by simp) n3316_0_0t2
private theorem n3316_0_0j3 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3316_0_0v (by simp) n3316_0_0t3
private theorem n3316_0_0j5 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3316_0_0v (by simp) n3316_0_0t5
private theorem n3316_0_0j6 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3316_0_0v (fun _ => activeSpan125) n3316_0_0t6
private theorem n3316_0_0j7 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3316_0_0v (by simp) n3316_0_0t7
private theorem n3316_0_0j8 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3316_0_0v (by simp) n3316_0_0t8
private theorem n3316_0_0j9 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3316_0_0v (by simp) n3316_0_0t9
private theorem n3316_0_0j4 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3316_valid endpointValue3317_valid endpointPass3316_4
private theorem n3316_0_0j10 : SpanFeatureComponent (atomOwner ⟨3316,by decide⟩) 125 (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) (⟨142093039,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3316_valid endpointValue3317_valid endpointPass3316_10
theorem atomReplay3316 : Numerics.SpanFeatureBounds (atomOwner ⟨3316,by decide⟩) (atomSpan ⟨3316,by decide⟩) (atomLeft ⟨3316,by decide⟩) (atomRight ⟨3316,by decide⟩) := by
  have hs : atomSpan ⟨3316,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3316,by decide⟩ = (⟨1052524669,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3316,by decide⟩ = (⟨142093039,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3316_0_0j0
  · exact n3316_0_0j1
  · exact n3316_0_0j2
  · exact n3316_0_0j3
  · exact n3316_0_0j4
  · exact n3316_0_0j5
  · exact n3316_0_0j6
  · exact n3316_0_0j7
  · exact n3316_0_0j8
  · exact n3316_0_0j9
  · exact n3316_0_0j10
private theorem n3317_0_0j0 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3317_0_0v (by simp) n3317_0_0t0
private theorem n3317_0_0j1 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3317_0_0v (by simp) n3317_0_0t1
private theorem n3317_0_0j2 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3317_0_0v (by simp) n3317_0_0t2
private theorem n3317_0_0j3 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3317_0_0v (by simp) n3317_0_0t3
private theorem n3317_0_0j5 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3317_0_0v (by simp) n3317_0_0t5
private theorem n3317_0_0j6 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3317_0_0v (fun _ => activeSpan125) n3317_0_0t6
private theorem n3317_0_0j7 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3317_0_0v (by simp) n3317_0_0t7
private theorem n3317_0_0j8 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3317_0_0v (by simp) n3317_0_0t8
private theorem n3317_0_0j9 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3317_0_0v (by simp) n3317_0_0t9
private theorem n3317_0_0j4 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3317_valid endpointValue3318_valid endpointPass3317_4
private theorem n3317_0_0j10 : SpanFeatureComponent (atomOwner ⟨3317,by decide⟩) 125 (⟨142093039,226492416,by decide,by decide⟩ : ℚ) (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3317_valid endpointValue3318_valid endpointPass3317_10
theorem atomReplay3317 : Numerics.SpanFeatureBounds (atomOwner ⟨3317,by decide⟩) (atomSpan ⟨3317,by decide⟩) (atomLeft ⟨3317,by decide⟩) (atomRight ⟨3317,by decide⟩) := by
  have hs : atomSpan ⟨3317,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3317,by decide⟩ = (⟨142093039,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3317,by decide⟩ = (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3317_0_0j0
  · exact n3317_0_0j1
  · exact n3317_0_0j2
  · exact n3317_0_0j3
  · exact n3317_0_0j4
  · exact n3317_0_0j5
  · exact n3317_0_0j6
  · exact n3317_0_0j7
  · exact n3317_0_0j8
  · exact n3317_0_0j9
  · exact n3317_0_0j10
private theorem n3318_0_0j0 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3318_0_0v (by simp) n3318_0_0t0
private theorem n3318_0_0j1 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3318_0_0v (by simp) n3318_0_0t1
private theorem n3318_0_0j2 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3318_0_0v (by simp) n3318_0_0t2
private theorem n3318_0_0j3 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3318_0_0v (by simp) n3318_0_0t3
private theorem n3318_0_0j5 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3318_0_0v (by simp) n3318_0_0t5
private theorem n3318_0_0j6 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3318_0_0v (fun _ => activeSpan125) n3318_0_0t6
private theorem n3318_0_0j7 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3318_0_0v (by simp) n3318_0_0t7
private theorem n3318_0_0j8 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3318_0_0v (by simp) n3318_0_0t8
private theorem n3318_0_0j9 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3318_0_0v (by simp) n3318_0_0t9
private theorem n3318_0_0j4 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3318_valid endpointValue3319_valid endpointPass3318_4
private theorem n3318_0_0j10 : SpanFeatureComponent (atomOwner ⟨3318,by decide⟩) 125 (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) (⟨3289293,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3318_valid endpointValue3319_valid endpointPass3318_10
theorem atomReplay3318 : Numerics.SpanFeatureBounds (atomOwner ⟨3318,by decide⟩) (atomSpan ⟨3318,by decide⟩) (atomLeft ⟨3318,by decide⟩) (atomRight ⟨3318,by decide⟩) := by
  have hs : atomSpan ⟨3318,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3318,by decide⟩ = (⟨28419049621,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3318,by decide⟩ = (⟨3289293,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3318_0_0j0
  · exact n3318_0_0j1
  · exact n3318_0_0j2
  · exact n3318_0_0j3
  · exact n3318_0_0j4
  · exact n3318_0_0j5
  · exact n3318_0_0j6
  · exact n3318_0_0j7
  · exact n3318_0_0j8
  · exact n3318_0_0j9
  · exact n3318_0_0j10
private theorem n3319_0_0j0 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3319_0_0v (by simp) n3319_0_0t0
private theorem n3319_0_0j1 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3319_0_0v (by simp) n3319_0_0t1
private theorem n3319_0_0j2 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3319_0_0v (by simp) n3319_0_0t2
private theorem n3319_0_0j3 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3319_0_0v (by simp) n3319_0_0t3
private theorem n3319_0_0j5 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3319_0_0v (by simp) n3319_0_0t5
private theorem n3319_0_0j6 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3319_0_0v (fun _ => activeSpan125) n3319_0_0t6
private theorem n3319_0_0j7 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3319_0_0v (by simp) n3319_0_0t7
private theorem n3319_0_0j8 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3319_0_0v (by simp) n3319_0_0t8
private theorem n3319_0_0j9 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3319_0_0v (by simp) n3319_0_0t9
private theorem n3319_0_0j4 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3319_valid endpointValue3320_valid endpointPass3319_4
private theorem n3319_0_0j10 : SpanFeatureComponent (atomOwner ⟨3319,by decide⟩) 125 (⟨3289293,5242880,by decide,by decide⟩ : ℚ) (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3319_valid endpointValue3320_valid endpointPass3319_10
theorem atomReplay3319 : Numerics.SpanFeatureBounds (atomOwner ⟨3319,by decide⟩) (atomSpan ⟨3319,by decide⟩) (atomLeft ⟨3319,by decide⟩) (atomRight ⟨3319,by decide⟩) := by
  have hs : atomSpan ⟨3319,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3319,by decide⟩ = (⟨3289293,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3319,by decide⟩ = (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3319_0_0j0
  · exact n3319_0_0j1
  · exact n3319_0_0j2
  · exact n3319_0_0j3
  · exact n3319_0_0j4
  · exact n3319_0_0j5
  · exact n3319_0_0j6
  · exact n3319_0_0j7
  · exact n3319_0_0j8
  · exact n3319_0_0j9
  · exact n3319_0_0j10
private theorem n3320_0_0j0 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3320_0_0v (by simp) n3320_0_0t0
private theorem n3320_0_0j1 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3320_0_0v (by simp) n3320_0_0t1
private theorem n3320_0_0j2 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3320_0_0v (by simp) n3320_0_0t2
private theorem n3320_0_0j3 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3320_0_0v (by simp) n3320_0_0t3
private theorem n3320_0_0j5 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3320_0_0v (by simp) n3320_0_0t5
private theorem n3320_0_0j6 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3320_0_0v (fun _ => activeSpan125) n3320_0_0t6
private theorem n3320_0_0j7 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3320_0_0v (by simp) n3320_0_0t7
private theorem n3320_0_0j8 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3320_0_0v (by simp) n3320_0_0t8
private theorem n3320_0_0j9 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3320_0_0v (by simp) n3320_0_0t9
private theorem n3320_0_0j4 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3320_valid endpointValue3321_valid endpointPass3320_4
private theorem n3320_0_0j10 : SpanFeatureComponent (atomOwner ⟨3320,by decide⟩) 125 (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3320_valid endpointValue3321_valid endpointPass3320_10
theorem atomReplay3320 : Numerics.SpanFeatureBounds (atomOwner ⟨3320,by decide⟩) (atomSpan ⟨3320,by decide⟩) (atomLeft ⟨3320,by decide⟩) (atomRight ⟨3320,by decide⟩) := by
  have hs : atomSpan ⟨3320,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3320,by decide⟩ = (⟨28419933491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3320,by decide⟩ = (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3320_0_0j0
  · exact n3320_0_0j1
  · exact n3320_0_0j2
  · exact n3320_0_0j3
  · exact n3320_0_0j4
  · exact n3320_0_0j5
  · exact n3320_0_0j6
  · exact n3320_0_0j7
  · exact n3320_0_0j8
  · exact n3320_0_0j9
  · exact n3320_0_0j10
private theorem n3321_0_0j0 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3321_0_0v (by simp) n3321_0_0t0
private theorem n3321_0_0j1 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3321_0_0v (by simp) n3321_0_0t1
private theorem n3321_0_0j2 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3321_0_0v (by simp) n3321_0_0t2
private theorem n3321_0_0j3 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3321_0_0v (by simp) n3321_0_0t3
private theorem n3321_0_0j5 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3321_0_0v (by simp) n3321_0_0t5
private theorem n3321_0_0j6 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3321_0_0v (fun _ => activeSpan125) n3321_0_0t6
private theorem n3321_0_0j7 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3321_0_0v (by simp) n3321_0_0t7
private theorem n3321_0_0j8 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3321_0_0v (by simp) n3321_0_0t8
private theorem n3321_0_0j9 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3321_0_0v (by simp) n3321_0_0t9
private theorem n3321_0_0j4 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3321_valid endpointValue3322_valid endpointPass3321_4
private theorem n3321_0_0j10 : SpanFeatureComponent (atomOwner ⟨3321,by decide⟩) 125 (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) (⟨42104915,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3321_valid endpointValue3322_valid endpointPass3321_10
theorem atomReplay3321 : Numerics.SpanFeatureBounds (atomOwner ⟨3321,by decide⟩) (atomSpan ⟨3321,by decide⟩) (atomLeft ⟨3321,by decide⟩) (atomRight ⟨3321,by decide⟩) := by
  have hs : atomSpan ⟨3321,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3321,by decide⟩ = (⟨3552546941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3321,by decide⟩ = (⟨42104915,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3321_0_0j0
  · exact n3321_0_0j1
  · exact n3321_0_0j2
  · exact n3321_0_0j3
  · exact n3321_0_0j4
  · exact n3321_0_0j5
  · exact n3321_0_0j6
  · exact n3321_0_0j7
  · exact n3321_0_0j8
  · exact n3321_0_0j9
  · exact n3321_0_0j10
private theorem n3322_0_0j0 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3322_0_0v (by simp) n3322_0_0t0
private theorem n3322_0_0j1 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3322_0_0v (by simp) n3322_0_0t1
private theorem n3322_0_0j2 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3322_0_0v (by simp) n3322_0_0t2
private theorem n3322_0_0j3 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3322_0_0v (by simp) n3322_0_0t3
private theorem n3322_0_0j5 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3322_0_0v (by simp) n3322_0_0t5
private theorem n3322_0_0j6 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3322_0_0v (fun _ => activeSpan125) n3322_0_0t6
private theorem n3322_0_0j7 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3322_0_0v (by simp) n3322_0_0t7
private theorem n3322_0_0j8 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3322_0_0v (by simp) n3322_0_0t8
private theorem n3322_0_0j9 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3322_0_0v (by simp) n3322_0_0t9
private theorem n3322_0_0j4 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3322_valid endpointValue3323_valid endpointPass3322_4
private theorem n3322_0_0j10 : SpanFeatureComponent (atomOwner ⟨3322,by decide⟩) 125 (⟨42104915,67108864,by decide,by decide⟩ : ℚ) (⟨55510273,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3322_valid endpointValue3323_valid endpointPass3322_10
theorem atomReplay3322 : Numerics.SpanFeatureBounds (atomOwner ⟨3322,by decide⟩) (atomSpan ⟨3322,by decide⟩) (atomLeft ⟨3322,by decide⟩) (atomRight ⟨3322,by decide⟩) := by
  have hs : atomSpan ⟨3322,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3322,by decide⟩ = (⟨42104915,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3322,by decide⟩ = (⟨55510273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3322_0_0j0
  · exact n3322_0_0j1
  · exact n3322_0_0j2
  · exact n3322_0_0j3
  · exact n3322_0_0j4
  · exact n3322_0_0j5
  · exact n3322_0_0j6
  · exact n3322_0_0j7
  · exact n3322_0_0j8
  · exact n3322_0_0j9
  · exact n3322_0_0j10
private theorem n3323_0_0j0 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3323_0_0v (by simp) n3323_0_0t0
private theorem n3323_0_0j1 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3323_0_0v (by simp) n3323_0_0t1
private theorem n3323_0_0j2 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3323_0_0v (by simp) n3323_0_0t2
private theorem n3323_0_0j3 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3323_0_0v (by simp) n3323_0_0t3
private theorem n3323_0_0j5 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3323_0_0v (by simp) n3323_0_0t5
private theorem n3323_0_0j6 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3323_0_0v (fun _ => activeSpan125) n3323_0_0t6
private theorem n3323_0_0j7 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3323_0_0v (by simp) n3323_0_0t7
private theorem n3323_0_0j8 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3323_0_0v (by simp) n3323_0_0t8
private theorem n3323_0_0j9 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3323_0_0v (by simp) n3323_0_0t9
private theorem n3323_0_0j4 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3323_valid endpointValue3324_valid endpointPass3323_4
private theorem n3323_0_0j10 : SpanFeatureComponent (atomOwner ⟨3323,by decide⟩) 125 (⟨55510273,88473600,by decide,by decide⟩ : ℚ) (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3323_valid endpointValue3324_valid endpointPass3323_10
theorem atomReplay3323 : Numerics.SpanFeatureBounds (atomOwner ⟨3323,by decide⟩) (atomSpan ⟨3323,by decide⟩) (atomLeft ⟨3323,by decide⟩) (atomRight ⟨3323,by decide⟩) := by
  have hs : atomSpan ⟨3323,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3323,by decide⟩ = (⟨55510273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3323,by decide⟩ = (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3323_0_0j0
  · exact n3323_0_0j1
  · exact n3323_0_0j2
  · exact n3323_0_0j3
  · exact n3323_0_0j4
  · exact n3323_0_0j5
  · exact n3323_0_0j6
  · exact n3323_0_0j7
  · exact n3323_0_0j8
  · exact n3323_0_0j9
  · exact n3323_0_0j10
private theorem n3324_0_0j0 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3324_0_0v (by simp) n3324_0_0t0
private theorem n3324_0_0j1 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3324_0_0v (by simp) n3324_0_0t1
private theorem n3324_0_0j2 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3324_0_0v (by simp) n3324_0_0t2
private theorem n3324_0_0j3 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3324_0_0v (by simp) n3324_0_0t3
private theorem n3324_0_0j5 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3324_0_0v (by simp) n3324_0_0t5
private theorem n3324_0_0j6 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3324_0_0v (fun _ => activeSpan125) n3324_0_0t6
private theorem n3324_0_0j7 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3324_0_0v (by simp) n3324_0_0t7
private theorem n3324_0_0j8 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3324_0_0v (by simp) n3324_0_0t8
private theorem n3324_0_0j9 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3324_0_0v (by simp) n3324_0_0t9
private theorem n3324_0_0j4 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3324_valid endpointValue3325_valid endpointPass3324_4
private theorem n3324_0_0j10 : SpanFeatureComponent (atomOwner ⟨3324,by decide⟩) 125 (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) (⟨131584001,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3324_valid endpointValue3325_valid endpointPass3324_10
theorem atomReplay3324 : Numerics.SpanFeatureBounds (atomOwner ⟨3324,by decide⟩) (atomSpan ⟨3324,by decide⟩) (atomLeft ⟨3324,by decide⟩) (atomRight ⟨3324,by decide⟩) := by
  have hs : atomSpan ⟨3324,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3324,by decide⟩ = (⟨1136868079,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3324,by decide⟩ = (⟨131584001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3324_0_0j0
  · exact n3324_0_0j1
  · exact n3324_0_0j2
  · exact n3324_0_0j3
  · exact n3324_0_0j4
  · exact n3324_0_0j5
  · exact n3324_0_0j6
  · exact n3324_0_0j7
  · exact n3324_0_0j8
  · exact n3324_0_0j9
  · exact n3324_0_0j10
private theorem n3325_0_0j0 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3325_0_0v (by simp) n3325_0_0t0
private theorem n3325_0_0j1 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3325_0_0v (by simp) n3325_0_0t1
private theorem n3325_0_0j2 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3325_0_0v (by simp) n3325_0_0t2
private theorem n3325_0_0j3 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3325_0_0v (by simp) n3325_0_0t3
private theorem n3325_0_0j5 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3325_0_0v (by simp) n3325_0_0t5
private theorem n3325_0_0j6 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3325_0_0v (fun _ => activeSpan125) n3325_0_0t6
private theorem n3325_0_0j7 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3325_0_0v (by simp) n3325_0_0t7
private theorem n3325_0_0j8 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3325_0_0v (by simp) n3325_0_0t8
private theorem n3325_0_0j9 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3325_0_0v (by simp) n3325_0_0t9
private theorem n3325_0_0j4 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3325_valid endpointValue3326_valid endpointPass3325_4
private theorem n3325_0_0j10 : SpanFeatureComponent (atomOwner ⟨3325,by decide⟩) 125 (⟨131584001,209715200,by decide,by decide⟩ : ℚ) (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3325_valid endpointValue3326_valid endpointPass3325_10
theorem atomReplay3325 : Numerics.SpanFeatureBounds (atomOwner ⟨3325,by decide⟩) (atomSpan ⟨3325,by decide⟩) (atomLeft ⟨3325,by decide⟩) (atomRight ⟨3325,by decide⟩) := by
  have hs : atomSpan ⟨3325,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3325,by decide⟩ = (⟨131584001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3325,by decide⟩ = (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3325_0_0j0
  · exact n3325_0_0j1
  · exact n3325_0_0j2
  · exact n3325_0_0j3
  · exact n3325_0_0j4
  · exact n3325_0_0j5
  · exact n3325_0_0j6
  · exact n3325_0_0j7
  · exact n3325_0_0j8
  · exact n3325_0_0j9
  · exact n3325_0_0j10
private theorem n3326_0_0j0 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3326_0_0v (by simp) n3326_0_0t0
private theorem n3326_0_0j1 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3326_0_0v (by simp) n3326_0_0t1
private theorem n3326_0_0j2 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3326_0_0v (by simp) n3326_0_0t2
private theorem n3326_0_0j3 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3326_0_0v (by simp) n3326_0_0t3
private theorem n3326_0_0j5 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3326_0_0v (by simp) n3326_0_0t5
private theorem n3326_0_0j6 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3326_0_0v (fun _ => activeSpan125) n3326_0_0t6
private theorem n3326_0_0j7 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3326_0_0v (by simp) n3326_0_0t7
private theorem n3326_0_0j8 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3326_0_0v (by simp) n3326_0_0t8
private theorem n3326_0_0j9 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3326_0_0v (by simp) n3326_0_0t9
private theorem n3326_0_0j4 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3326_valid endpointValue3327_valid endpointPass3326_4
private theorem n3326_0_0j10 : SpanFeatureComponent (atomOwner ⟨3326,by decide⟩) 125 (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) (⟨17764393,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3326_valid endpointValue3327_valid endpointPass3326_10
theorem atomReplay3326 : Numerics.SpanFeatureBounds (atomOwner ⟨3326,by decide⟩) (atomSpan ⟨3326,by decide⟩) (atomLeft ⟨3326,by decide⟩) (atomRight ⟨3326,by decide⟩) := by
  have hs : atomSpan ⟨3326,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3326,by decide⟩ = (⟨28422586493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3326,by decide⟩ = (⟨17764393,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3326_0_0j0
  · exact n3326_0_0j1
  · exact n3326_0_0j2
  · exact n3326_0_0j3
  · exact n3326_0_0j4
  · exact n3326_0_0j5
  · exact n3326_0_0j6
  · exact n3326_0_0j7
  · exact n3326_0_0j8
  · exact n3326_0_0j9
  · exact n3326_0_0j10
private theorem n3327_0_0j0 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3327_0_0v (by simp) n3327_0_0t0
private theorem n3327_0_0j1 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3327_0_0v (by simp) n3327_0_0t1
private theorem n3327_0_0j2 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3327_0_0v (by simp) n3327_0_0t2
private theorem n3327_0_0j3 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3327_0_0v (by simp) n3327_0_0t3
private theorem n3327_0_0j5 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3327_0_0v (by simp) n3327_0_0t5
private theorem n3327_0_0j6 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3327_0_0v (fun _ => activeSpan125) n3327_0_0t6
private theorem n3327_0_0j7 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3327_0_0v (by simp) n3327_0_0t7
private theorem n3327_0_0j8 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3327_0_0v (by simp) n3327_0_0t8
private theorem n3327_0_0j9 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3327_0_0v (by simp) n3327_0_0t9
private theorem n3327_0_0j4 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3327_valid endpointValue3328_valid endpointPass3327_4
private theorem n3327_0_0j10 : SpanFeatureComponent (atomOwner ⟨3327,by decide⟩) 125 (⟨17764393,28311552,by decide,by decide⟩ : ℚ) (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3327_valid endpointValue3328_valid endpointPass3327_10
theorem atomReplay3327 : Numerics.SpanFeatureBounds (atomOwner ⟨3327,by decide⟩) (atomSpan ⟨3327,by decide⟩) (atomLeft ⟨3327,by decide⟩) (atomRight ⟨3327,by decide⟩) := by
  have hs : atomSpan ⟨3327,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3327,by decide⟩ = (⟨17764393,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3327,by decide⟩ = (⟨1052721153,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3327_0_0j0
  · exact n3327_0_0j1
  · exact n3327_0_0j2
  · exact n3327_0_0j3
  · exact n3327_0_0j4
  · exact n3327_0_0j5
  · exact n3327_0_0j6
  · exact n3327_0_0j7
  · exact n3327_0_0j8
  · exact n3327_0_0j9
  · exact n3327_0_0j10

theorem replayPart103 : CoversIndices AtomReplayed 3296 3328 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3296 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3296
  · intro h
    exact atomReplay3297
  · intro h
    exact atomReplay3298
  · intro h
    exact atomReplay3299
  · intro h
    exact atomReplay3300
  · intro h
    exact atomReplay3301
  · intro h
    exact atomReplay3302
  · intro h
    exact atomReplay3303
  · intro h
    exact atomReplay3304
  · intro h
    exact atomReplay3305
  · intro h
    exact atomReplay3306
  · intro h
    exact atomReplay3307
  · intro h
    exact atomReplay3308
  · intro h
    exact atomReplay3309
  · intro h
    exact atomReplay3310
  · intro h
    exact atomReplay3311
  · intro h
    exact atomReplay3312
  · intro h
    exact atomReplay3313
  · intro h
    exact atomReplay3314
  · intro h
    exact atomReplay3315
  · intro h
    exact atomReplay3316
  · intro h
    exact atomReplay3317
  · intro h
    exact atomReplay3318
  · intro h
    exact atomReplay3319
  · intro h
    exact atomReplay3320
  · intro h
    exact atomReplay3321
  · intro h
    exact atomReplay3322
  · intro h
    exact atomReplay3323
  · intro h
    exact atomReplay3324
  · intro h
    exact atomReplay3325
  · intro h
    exact atomReplay3326
  · intro h
    exact atomReplay3327
end Frankl.CertificateFeature
