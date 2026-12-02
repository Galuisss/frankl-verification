import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part089
import Frankl.CertificateFeatureReplay.Part087
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2848_0_0j0 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2848_0_0v (by simp) n2848_0_0t0
private theorem n2848_0_0j1 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2848_0_0v (by simp) n2848_0_0t1
private theorem n2848_0_0j2 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2848_0_0v (by simp) n2848_0_0t2
private theorem n2848_0_0j3 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2848_0_0v (by simp) n2848_0_0t3
private theorem n2848_0_0j5 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2848_0_0v (by simp) n2848_0_0t5
private theorem n2848_0_0j6 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2848_0_0v (fun _ => activeSpan124) n2848_0_0t6
private theorem n2848_0_0j7 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2848_0_0v (by simp) n2848_0_0t7
private theorem n2848_0_0j8 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2848_0_0v (by simp) n2848_0_0t8
private theorem n2848_0_0j9 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2848_0_0v (by simp) n2848_0_0t9
private theorem n2848_0_0j4 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2848_valid endpointValue2849_valid endpointPass2848_4
private theorem n2848_0_0j10 : SpanFeatureComponent (atomOwner ⟨2848,by decide⟩) 124 (⟨141363941,226492416,by decide,by decide⟩ : ℚ) (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2848_valid endpointValue2849_valid endpointPass2848_10
theorem atomReplay2848 : Numerics.SpanFeatureBounds (atomOwner ⟨2848,by decide⟩) (atomSpan ⟨2848,by decide⟩) (atomLeft ⟨2848,by decide⟩) (atomRight ⟨2848,by decide⟩) := by
  have hs : atomSpan ⟨2848,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2848,by decide⟩ = (⟨141363941,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2848,by decide⟩ = (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2848_0_0j0
  · exact n2848_0_0j1
  · exact n2848_0_0j2
  · exact n2848_0_0j3
  · exact n2848_0_0j4
  · exact n2848_0_0j5
  · exact n2848_0_0j6
  · exact n2848_0_0j7
  · exact n2848_0_0j8
  · exact n2848_0_0j9
  · exact n2848_0_0j10
private theorem n2849_0_0j0 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2849_0_0v (by simp) n2849_0_0t0
private theorem n2849_0_0j1 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2849_0_0v (by simp) n2849_0_0t1
private theorem n2849_0_0j2 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2849_0_0v (by simp) n2849_0_0t2
private theorem n2849_0_0j3 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2849_0_0v (by simp) n2849_0_0t3
private theorem n2849_0_0j5 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2849_0_0v (by simp) n2849_0_0t5
private theorem n2849_0_0j6 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2849_0_0v (fun _ => activeSpan124) n2849_0_0t6
private theorem n2849_0_0j7 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2849_0_0v (by simp) n2849_0_0t7
private theorem n2849_0_0j8 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2849_0_0v (by simp) n2849_0_0t8
private theorem n2849_0_0j9 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2849_0_0v (by simp) n2849_0_0t9
private theorem n2849_0_0j4 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2849_valid endpointValue2850_valid endpointPass2849_4
private theorem n2849_0_0j10 : SpanFeatureComponent (atomOwner ⟨2849,by decide⟩) 124 (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) (⟨2208865,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2849_valid endpointValue2850_valid endpointPass2849_10
theorem atomReplay2849 : Numerics.SpanFeatureBounds (atomOwner ⟨2849,by decide⟩) (atomSpan ⟨2849,by decide⟩) (atomLeft ⟨2849,by decide⟩) (atomRight ⟨2849,by decide⟩) := by
  have hs : atomSpan ⟨2849,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2849,by decide⟩ = (⟨1047152987,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2849,by decide⟩ = (⟨2208865,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2849_0_0j0
  · exact n2849_0_0j1
  · exact n2849_0_0j2
  · exact n2849_0_0j3
  · exact n2849_0_0j4
  · exact n2849_0_0j5
  · exact n2849_0_0j6
  · exact n2849_0_0j7
  · exact n2849_0_0j8
  · exact n2849_0_0j9
  · exact n2849_0_0j10
private theorem n2850_0_0j0 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2850_0_0v (by simp) n2850_0_0t0
private theorem n2850_0_0j1 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2850_0_0v (by simp) n2850_0_0t1
private theorem n2850_0_0j2 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2850_0_0v (by simp) n2850_0_0t2
private theorem n2850_0_0j3 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2850_0_0v (by simp) n2850_0_0t3
private theorem n2850_0_0j5 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2850_0_0v (by simp) n2850_0_0t5
private theorem n2850_0_0j6 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2850_0_0v (fun _ => activeSpan124) n2850_0_0t6
private theorem n2850_0_0j7 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2850_0_0v (by simp) n2850_0_0t7
private theorem n2850_0_0j8 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2850_0_0v (by simp) n2850_0_0t8
private theorem n2850_0_0j9 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2850_0_0v (by simp) n2850_0_0t9
private theorem n2850_0_0j4 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2850_valid endpointValue2851_valid endpointPass2850_4
private theorem n2850_0_0j10 : SpanFeatureComponent (atomOwner ⟨2850,by decide⟩) 124 (⟨2208865,3538944,by decide,by decide⟩ : ℚ) (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2850_valid endpointValue2851_valid endpointPass2850_10
theorem atomReplay2850 : Numerics.SpanFeatureBounds (atomOwner ⟨2850,by decide⟩) (atomSpan ⟨2850,by decide⟩) (atomLeft ⟨2850,by decide⟩) (atomRight ⟨2850,by decide⟩) := by
  have hs : atomSpan ⟨2850,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2850,by decide⟩ = (⟨2208865,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2850,by decide⟩ = (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2850_0_0j0
  · exact n2850_0_0j1
  · exact n2850_0_0j2
  · exact n2850_0_0j3
  · exact n2850_0_0j4
  · exact n2850_0_0j5
  · exact n2850_0_0j6
  · exact n2850_0_0j7
  · exact n2850_0_0j8
  · exact n2850_0_0j9
  · exact n2850_0_0j10
private theorem n2851_0_0j0 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2851_0_0v (by simp) n2851_0_0t0
private theorem n2851_0_0j1 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2851_0_0v (by simp) n2851_0_0t1
private theorem n2851_0_0j2 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2851_0_0v (by simp) n2851_0_0t2
private theorem n2851_0_0j3 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2851_0_0v (by simp) n2851_0_0t3
private theorem n2851_0_0j5 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2851_0_0v (by simp) n2851_0_0t5
private theorem n2851_0_0j6 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2851_0_0v (fun _ => activeSpan124) n2851_0_0t6
private theorem n2851_0_0j7 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2851_0_0v (by simp) n2851_0_0t7
private theorem n2851_0_0j8 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2851_0_0v (by simp) n2851_0_0t8
private theorem n2851_0_0j9 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2851_0_0v (by simp) n2851_0_0t9
private theorem n2851_0_0j4 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2851_valid endpointValue2852_valid endpointPass2851_4
private theorem n2851_0_0j10 : SpanFeatureComponent (atomOwner ⟨2851,by decide⟩) 124 (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) (⟨130898849,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2851_valid endpointValue2852_valid endpointPass2851_10
theorem atomReplay2851 : Numerics.SpanFeatureBounds (atomOwner ⟨2851,by decide⟩) (atomSpan ⟨2851,by decide⟩) (atomLeft ⟨2851,by decide⟩) (atomRight ⟨2851,by decide⟩) := by
  have hs : atomSpan ⟨2851,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2851,by decide⟩ = (⟨28273812247,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2851,by decide⟩ = (⟨130898849,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2851_0_0j0
  · exact n2851_0_0j1
  · exact n2851_0_0j2
  · exact n2851_0_0j3
  · exact n2851_0_0j4
  · exact n2851_0_0j5
  · exact n2851_0_0j6
  · exact n2851_0_0j7
  · exact n2851_0_0j8
  · exact n2851_0_0j9
  · exact n2851_0_0j10
private theorem n2852_0_0j0 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2852_0_0v (by simp) n2852_0_0t0
private theorem n2852_0_0j1 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2852_0_0v (by simp) n2852_0_0t1
private theorem n2852_0_0j2 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2852_0_0v (by simp) n2852_0_0t2
private theorem n2852_0_0j3 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2852_0_0v (by simp) n2852_0_0t3
private theorem n2852_0_0j5 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2852_0_0v (by simp) n2852_0_0t5
private theorem n2852_0_0j6 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2852_0_0v (fun _ => activeSpan124) n2852_0_0t6
private theorem n2852_0_0j7 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2852_0_0v (by simp) n2852_0_0t7
private theorem n2852_0_0j8 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2852_0_0v (by simp) n2852_0_0t8
private theorem n2852_0_0j9 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2852_0_0v (by simp) n2852_0_0t9
private theorem n2852_0_0j4 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2852_valid endpointValue2853_valid endpointPass2852_4
private theorem n2852_0_0j10 : SpanFeatureComponent (atomOwner ⟨2852,by decide⟩) 124 (⟨130898849,209715200,by decide,by decide⟩ : ℚ) (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2852_valid endpointValue2853_valid endpointPass2852_10
theorem atomReplay2852 : Numerics.SpanFeatureBounds (atomOwner ⟨2852,by decide⟩) (atomSpan ⟨2852,by decide⟩) (atomLeft ⟨2852,by decide⟩) (atomRight ⟨2852,by decide⟩) := by
  have hs : atomSpan ⟨2852,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2852,by decide⟩ = (⟨130898849,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2852,by decide⟩ = (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2852_0_0j0
  · exact n2852_0_0j1
  · exact n2852_0_0j2
  · exact n2852_0_0j3
  · exact n2852_0_0j4
  · exact n2852_0_0j5
  · exact n2852_0_0j6
  · exact n2852_0_0j7
  · exact n2852_0_0j8
  · exact n2852_0_0j9
  · exact n2852_0_0j10
private theorem n2853_0_0j0 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2853_0_0v (by simp) n2853_0_0t0
private theorem n2853_0_0j1 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2853_0_0v (by simp) n2853_0_0t1
private theorem n2853_0_0j2 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2853_0_0v (by simp) n2853_0_0t2
private theorem n2853_0_0j3 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2853_0_0v (by simp) n2853_0_0t3
private theorem n2853_0_0j5 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2853_0_0v (by simp) n2853_0_0t5
private theorem n2853_0_0j6 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2853_0_0v (fun _ => activeSpan124) n2853_0_0t6
private theorem n2853_0_0j7 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2853_0_0v (by simp) n2853_0_0t7
private theorem n2853_0_0j8 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2853_0_0v (by simp) n2853_0_0t8
private theorem n2853_0_0j9 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2853_0_0v (by simp) n2853_0_0t9
private theorem n2853_0_0j4 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2853_valid endpointValue2854_valid endpointPass2853_4
private theorem n2853_0_0j10 : SpanFeatureComponent (atomOwner ⟨2853,by decide⟩) 124 (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) (⟨441794161,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2853_valid endpointValue2854_valid endpointPass2853_10
theorem atomReplay2853 : Numerics.SpanFeatureBounds (atomOwner ⟨2853,by decide⟩) (atomSpan ⟨2853,by decide⟩) (atomLeft ⟨2853,by decide⟩) (atomRight ⟨2853,by decide⟩) := by
  have hs : atomSpan ⟨2853,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2853,by decide⟩ = (⟨5654897881,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2853,by decide⟩ = (⟨441794161,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2853_0_0j0
  · exact n2853_0_0j1
  · exact n2853_0_0j2
  · exact n2853_0_0j3
  · exact n2853_0_0j4
  · exact n2853_0_0j5
  · exact n2853_0_0j6
  · exact n2853_0_0j7
  · exact n2853_0_0j8
  · exact n2853_0_0j9
  · exact n2853_0_0j10
private theorem n2854_0_0j0 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2854_0_0v (by simp) n2854_0_0t0
private theorem n2854_0_0j1 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2854_0_0v (by simp) n2854_0_0t1
private theorem n2854_0_0j2 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2854_0_0v (by simp) n2854_0_0t2
private theorem n2854_0_0j3 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2854_0_0v (by simp) n2854_0_0t3
private theorem n2854_0_0j5 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2854_0_0v (by simp) n2854_0_0t5
private theorem n2854_0_0j6 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2854_0_0v (fun _ => activeSpan124) n2854_0_0t6
private theorem n2854_0_0j7 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2854_0_0v (by simp) n2854_0_0t7
private theorem n2854_0_0j8 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2854_0_0v (by simp) n2854_0_0t8
private theorem n2854_0_0j9 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2854_0_0v (by simp) n2854_0_0t9
private theorem n2854_0_0j4 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2854_valid endpointValue2855_valid endpointPass2854_4
private theorem n2854_0_0j10 : SpanFeatureComponent (atomOwner ⟨2854,by decide⟩) 124 (⟨441794161,707788800,by decide,by decide⟩ : ℚ) (⟨41889129,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2854_valid endpointValue2855_valid endpointPass2854_10
theorem atomReplay2854 : Numerics.SpanFeatureBounds (atomOwner ⟨2854,by decide⟩) (atomSpan ⟨2854,by decide⟩) (atomLeft ⟨2854,by decide⟩) (atomRight ⟨2854,by decide⟩) := by
  have hs : atomSpan ⟨2854,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2854,by decide⟩ = (⟨441794161,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2854,by decide⟩ = (⟨41889129,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2854_0_0j0
  · exact n2854_0_0j1
  · exact n2854_0_0j2
  · exact n2854_0_0j3
  · exact n2854_0_0j4
  · exact n2854_0_0j5
  · exact n2854_0_0j6
  · exact n2854_0_0j7
  · exact n2854_0_0j8
  · exact n2854_0_0j9
  · exact n2854_0_0j10
private theorem n2855_0_0j0 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2855_0_0v (by simp) n2855_0_0t0
private theorem n2855_0_0j1 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2855_0_0v (by simp) n2855_0_0t1
private theorem n2855_0_0j2 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2855_0_0v (by simp) n2855_0_0t2
private theorem n2855_0_0j3 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2855_0_0v (by simp) n2855_0_0t3
private theorem n2855_0_0j5 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2855_0_0v (by simp) n2855_0_0t5
private theorem n2855_0_0j6 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2855_0_0v (fun _ => activeSpan124) n2855_0_0t6
private theorem n2855_0_0j7 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2855_0_0v (by simp) n2855_0_0t7
private theorem n2855_0_0j8 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2855_0_0v (by simp) n2855_0_0t8
private theorem n2855_0_0j9 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2855_0_0v (by simp) n2855_0_0t9
private theorem n2855_0_0j4 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2855_valid endpointValue2856_valid endpointPass2855_4
private theorem n2855_0_0j10 : SpanFeatureComponent (atomOwner ⟨2855,by decide⟩) 124 (⟨41889129,67108864,by decide,by decide⟩ : ℚ) (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2855_valid endpointValue2856_valid endpointPass2855_10
theorem atomReplay2855 : Numerics.SpanFeatureBounds (atomOwner ⟨2855,by decide⟩) (atomSpan ⟨2855,by decide⟩) (atomLeft ⟨2855,by decide⟩) (atomRight ⟨2855,by decide⟩) := by
  have hs : atomSpan ⟨2855,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2855,by decide⟩ = (⟨41889129,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2855,by decide⟩ = (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2855_0_0j0
  · exact n2855_0_0j1
  · exact n2855_0_0j2
  · exact n2855_0_0j3
  · exact n2855_0_0j4
  · exact n2855_0_0j5
  · exact n2855_0_0j6
  · exact n2855_0_0j7
  · exact n2855_0_0j8
  · exact n2855_0_0j9
  · exact n2855_0_0j10
private theorem n2856_0_0j0 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2856_0_0v (by simp) n2856_0_0t0
private theorem n2856_0_0j1 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2856_0_0v (by simp) n2856_0_0t1
private theorem n2856_0_0j2 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2856_0_0v (by simp) n2856_0_0t2
private theorem n2856_0_0j3 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2856_0_0v (by simp) n2856_0_0t3
private theorem n2856_0_0j5 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2856_0_0v (by simp) n2856_0_0t5
private theorem n2856_0_0j6 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2856_0_0v (fun _ => activeSpan124) n2856_0_0t6
private theorem n2856_0_0j7 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2856_0_0v (by simp) n2856_0_0t7
private theorem n2856_0_0j8 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2856_0_0v (by simp) n2856_0_0t8
private theorem n2856_0_0j9 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2856_0_0v (by simp) n2856_0_0t9
private theorem n2856_0_0j4 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2856_valid endpointValue2857_valid endpointPass2856_4
private theorem n2856_0_0j10 : SpanFeatureComponent (atomOwner ⟨2856,by decide⟩) 124 (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2856_valid endpointValue2857_valid endpointPass2856_10
theorem atomReplay2856 : Numerics.SpanFeatureBounds (atomOwner ⟨2856,by decide⟩) (atomSpan ⟨2856,by decide⟩) (atomLeft ⟨2856,by decide⟩) (atomRight ⟨2856,by decide⟩) := by
  have hs : atomSpan ⟨2856,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2856,by decide⟩ = (⟨3534437089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2856,by decide⟩ = (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2856_0_0j0
  · exact n2856_0_0j1
  · exact n2856_0_0j2
  · exact n2856_0_0j3
  · exact n2856_0_0j4
  · exact n2856_0_0j5
  · exact n2856_0_0j6
  · exact n2856_0_0j7
  · exact n2856_0_0j8
  · exact n2856_0_0j9
  · exact n2856_0_0j10
private theorem n2857_0_0j0 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2857_0_0v (by simp) n2857_0_0t0
private theorem n2857_0_0j1 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2857_0_0v (by simp) n2857_0_0t1
private theorem n2857_0_0j2 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2857_0_0v (by simp) n2857_0_0t2
private theorem n2857_0_0j3 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2857_0_0v (by simp) n2857_0_0t3
private theorem n2857_0_0j5 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2857_0_0v (by simp) n2857_0_0t5
private theorem n2857_0_0j6 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2857_0_0v (fun _ => activeSpan124) n2857_0_0t6
private theorem n2857_0_0j7 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2857_0_0v (by simp) n2857_0_0t7
private theorem n2857_0_0j8 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2857_0_0v (by simp) n2857_0_0t8
private theorem n2857_0_0j9 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2857_0_0v (by simp) n2857_0_0t9
private theorem n2857_0_0j4 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2857_valid endpointValue2858_valid endpointPass2857_4
private theorem n2857_0_0j10 : SpanFeatureComponent (atomOwner ⟨2857,by decide⟩) 124 (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) (⟨799,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2857_valid endpointValue2858_valid endpointPass2857_10
theorem atomReplay2857 : Numerics.SpanFeatureBounds (atomOwner ⟨2857,by decide⟩) (atomSpan ⟨2857,by decide⟩) (atomLeft ⟨2857,by decide⟩) (atomRight ⟨2857,by decide⟩) := by
  have hs : atomSpan ⟨2857,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2857,by decide⟩ = (⟨28275830209,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2857,by decide⟩ = (⟨799,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2857_0_0j0
  · exact n2857_0_0j1
  · exact n2857_0_0j2
  · exact n2857_0_0j3
  · exact n2857_0_0j4
  · exact n2857_0_0j5
  · exact n2857_0_0j6
  · exact n2857_0_0j7
  · exact n2857_0_0j8
  · exact n2857_0_0j9
  · exact n2857_0_0j10
private theorem n2858_0_0j0 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2858_0_0v (by simp) n2858_0_0t0
private theorem n2858_0_0j1 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2858_0_0v (by simp) n2858_0_0t1
private theorem n2858_0_0j2 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2858_0_0v (by simp) n2858_0_0t2
private theorem n2858_0_0j3 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2858_0_0v (by simp) n2858_0_0t3
private theorem n2858_0_0j5 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2858_0_0v (by simp) n2858_0_0t5
private theorem n2858_0_0j6 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2858_0_0v (fun _ => activeSpan124) n2858_0_0t6
private theorem n2858_0_0j7 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2858_0_0v (by simp) n2858_0_0t7
private theorem n2858_0_0j8 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2858_0_0v (by simp) n2858_0_0t8
private theorem n2858_0_0j9 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2858_0_0v (by simp) n2858_0_0t9
private theorem n2858_0_0j4 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2858_valid endpointValue2859_valid endpointPass2858_4
private theorem n2858_0_0j10 : SpanFeatureComponent (atomOwner ⟨2858,by decide⟩) 124 (⟨799,1280,by decide,by decide⟩ : ℚ) (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2858_valid endpointValue2859_valid endpointPass2858_10
theorem atomReplay2858 : Numerics.SpanFeatureBounds (atomOwner ⟨2858,by decide⟩) (atomSpan ⟨2858,by decide⟩) (atomLeft ⟨2858,by decide⟩) (atomRight ⟨2858,by decide⟩) := by
  have hs : atomSpan ⟨2858,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2858,by decide⟩ = (⟨799,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2858,by decide⟩ = (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2858_0_0j0
  · exact n2858_0_0j1
  · exact n2858_0_0j2
  · exact n2858_0_0j3
  · exact n2858_0_0j4
  · exact n2858_0_0j5
  · exact n2858_0_0j6
  · exact n2858_0_0j7
  · exact n2858_0_0j8
  · exact n2858_0_0j9
  · exact n2858_0_0j10
private theorem n2859_0_0j0 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2859_0_0v (by simp) n2859_0_0t0
private theorem n2859_0_0j1 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2859_0_0v (by simp) n2859_0_0t1
private theorem n2859_0_0j2 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2859_0_0v (by simp) n2859_0_0t2
private theorem n2859_0_0j3 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2859_0_0v (by simp) n2859_0_0t3
private theorem n2859_0_0j5 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2859_0_0v (by simp) n2859_0_0t5
private theorem n2859_0_0j6 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2859_0_0v (fun _ => activeSpan124) n2859_0_0t6
private theorem n2859_0_0j7 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2859_0_0v (by simp) n2859_0_0t7
private theorem n2859_0_0j8 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2859_0_0v (by simp) n2859_0_0t8
private theorem n2859_0_0j9 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2859_0_0v (by simp) n2859_0_0t9
private theorem n2859_0_0j4 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2859_valid endpointValue2860_valid endpointPass2859_4
private theorem n2859_0_0j10 : SpanFeatureComponent (atomOwner ⟨2859,by decide⟩) 124 (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) (⟨141384119,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2859_valid endpointValue2860_valid endpointPass2859_10
theorem atomReplay2859 : Numerics.SpanFeatureBounds (atomOwner ⟨2859,by decide⟩) (atomSpan ⟨2859,by decide⟩) (atomLeft ⟨2859,by decide⟩) (atomRight ⟨2859,by decide⟩) := by
  have hs : atomSpan ⟨2859,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2859,by decide⟩ = (⟨28276493759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2859,by decide⟩ = (⟨141384119,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2859_0_0j0
  · exact n2859_0_0j1
  · exact n2859_0_0j2
  · exact n2859_0_0j3
  · exact n2859_0_0j4
  · exact n2859_0_0j5
  · exact n2859_0_0j6
  · exact n2859_0_0j7
  · exact n2859_0_0j8
  · exact n2859_0_0j9
  · exact n2859_0_0j10
private theorem n2860_0_0j0 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2860_0_0v (by simp) n2860_0_0t0
private theorem n2860_0_0j1 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2860_0_0v (by simp) n2860_0_0t1
private theorem n2860_0_0j2 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2860_0_0v (by simp) n2860_0_0t2
private theorem n2860_0_0j3 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2860_0_0v (by simp) n2860_0_0t3
private theorem n2860_0_0j5 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2860_0_0v (by simp) n2860_0_0t5
private theorem n2860_0_0j6 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2860_0_0v (fun _ => activeSpan124) n2860_0_0t6
private theorem n2860_0_0j7 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2860_0_0v (by simp) n2860_0_0t7
private theorem n2860_0_0j8 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2860_0_0v (by simp) n2860_0_0t8
private theorem n2860_0_0j9 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2860_0_0v (by simp) n2860_0_0t9
private theorem n2860_0_0j4 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2860_valid endpointValue2861_valid endpointPass2860_4
private theorem n2860_0_0j10 : SpanFeatureComponent (atomOwner ⟨2860,by decide⟩) 124 (⟨141384119,226492416,by decide,by decide⟩ : ℚ) (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2860_valid endpointValue2861_valid endpointPass2860_10
theorem atomReplay2860 : Numerics.SpanFeatureBounds (atomOwner ⟨2860,by decide⟩) (atomSpan ⟨2860,by decide⟩) (atomLeft ⟨2860,by decide⟩) (atomRight ⟨2860,by decide⟩) := by
  have hs : atomSpan ⟨2860,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2860,by decide⟩ = (⟨141384119,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2860,by decide⟩ = (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2860_0_0j0
  · exact n2860_0_0j1
  · exact n2860_0_0j2
  · exact n2860_0_0j3
  · exact n2860_0_0j4
  · exact n2860_0_0j5
  · exact n2860_0_0j6
  · exact n2860_0_0j7
  · exact n2860_0_0j8
  · exact n2860_0_0j9
  · exact n2860_0_0j10
private theorem n2861_0_0j0 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2861_0_0v (by simp) n2861_0_0t0
private theorem n2861_0_0j1 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2861_0_0v (by simp) n2861_0_0t1
private theorem n2861_0_0j2 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2861_0_0v (by simp) n2861_0_0t2
private theorem n2861_0_0j3 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2861_0_0v (by simp) n2861_0_0t3
private theorem n2861_0_0j5 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2861_0_0v (by simp) n2861_0_0t5
private theorem n2861_0_0j6 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2861_0_0v (fun _ => activeSpan124) n2861_0_0t6
private theorem n2861_0_0j7 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2861_0_0v (by simp) n2861_0_0t7
private theorem n2861_0_0j8 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2861_0_0v (by simp) n2861_0_0t8
private theorem n2861_0_0j9 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2861_0_0v (by simp) n2861_0_0t9
private theorem n2861_0_0j4 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2861_valid endpointValue2862_valid endpointPass2861_4
private theorem n2861_0_0j10 : SpanFeatureComponent (atomOwner ⟨2861,by decide⟩) 124 (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) (⟨441835631,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2861_valid endpointValue2862_valid endpointPass2861_10
theorem atomReplay2861 : Numerics.SpanFeatureBounds (atomOwner ⟨2861,by decide⟩) (atomSpan ⟨2861,by decide⟩) (atomLeft ⟨2861,by decide⟩) (atomRight ⟨2861,by decide⟩) := by
  have hs : atomSpan ⟨2861,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2861,by decide⟩ = (⟨1047301951,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2861,by decide⟩ = (⟨441835631,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2861_0_0j0
  · exact n2861_0_0j1
  · exact n2861_0_0j2
  · exact n2861_0_0j3
  · exact n2861_0_0j4
  · exact n2861_0_0j5
  · exact n2861_0_0j6
  · exact n2861_0_0j7
  · exact n2861_0_0j8
  · exact n2861_0_0j9
  · exact n2861_0_0j10
private theorem n2862_0_0j0 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2862_0_0v (by simp) n2862_0_0t0
private theorem n2862_0_0j1 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2862_0_0v (by simp) n2862_0_0t1
private theorem n2862_0_0j2 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2862_0_0v (by simp) n2862_0_0t2
private theorem n2862_0_0j3 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2862_0_0v (by simp) n2862_0_0t3
private theorem n2862_0_0j5 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2862_0_0v (by simp) n2862_0_0t5
private theorem n2862_0_0j6 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2862_0_0v (fun _ => activeSpan124) n2862_0_0t6
private theorem n2862_0_0j7 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2862_0_0v (by simp) n2862_0_0t7
private theorem n2862_0_0j8 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2862_0_0v (by simp) n2862_0_0t8
private theorem n2862_0_0j9 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2862_0_0v (by simp) n2862_0_0t9
private theorem n2862_0_0j4 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2862_valid endpointValue2863_valid endpointPass2862_4
private theorem n2862_0_0j10 : SpanFeatureComponent (atomOwner ⟨2862,by decide⟩) 124 (⟨441835631,707788800,by decide,by decide⟩ : ℚ) (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2862_valid endpointValue2863_valid endpointPass2862_10
theorem atomReplay2862 : Numerics.SpanFeatureBounds (atomOwner ⟨2862,by decide⟩) (atomSpan ⟨2862,by decide⟩) (atomLeft ⟨2862,by decide⟩) (atomRight ⟨2862,by decide⟩) := by
  have hs : atomSpan ⟨2862,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2862,by decide⟩ = (⟨441835631,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2862,by decide⟩ = (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2862_0_0j0
  · exact n2862_0_0j1
  · exact n2862_0_0j2
  · exact n2862_0_0j3
  · exact n2862_0_0j4
  · exact n2862_0_0j5
  · exact n2862_0_0j6
  · exact n2862_0_0j7
  · exact n2862_0_0j8
  · exact n2862_0_0j9
  · exact n2862_0_0j10
private theorem n2863_0_0j0 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2863_0_0v (by simp) n2863_0_0t0
private theorem n2863_0_0j1 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2863_0_0v (by simp) n2863_0_0t1
private theorem n2863_0_0j2 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2863_0_0v (by simp) n2863_0_0t2
private theorem n2863_0_0j3 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2863_0_0v (by simp) n2863_0_0t3
private theorem n2863_0_0j5 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2863_0_0v (by simp) n2863_0_0t5
private theorem n2863_0_0j6 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2863_0_0v (fun _ => activeSpan124) n2863_0_0t6
private theorem n2863_0_0j7 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2863_0_0v (by simp) n2863_0_0t7
private theorem n2863_0_0j8 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2863_0_0v (by simp) n2863_0_0t8
private theorem n2863_0_0j9 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2863_0_0v (by simp) n2863_0_0t9
private theorem n2863_0_0j4 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2863_valid endpointValue2864_valid endpointPass2863_4
private theorem n2863_0_0j10 : SpanFeatureComponent (atomOwner ⟨2863,by decide⟩) 124 (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) (⟨130917279,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2863_valid endpointValue2864_valid endpointPass2863_10
theorem atomReplay2863 : Numerics.SpanFeatureBounds (atomOwner ⟨2863,by decide⟩) (atomSpan ⟨2863,by decide⟩) (atomLeft ⟨2863,by decide⟩) (atomRight ⟨2863,by decide⟩) := by
  have hs : atomSpan ⟨2863,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2863,by decide⟩ = (⟨5655561383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2863,by decide⟩ = (⟨130917279,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2863_0_0j0
  · exact n2863_0_0j1
  · exact n2863_0_0j2
  · exact n2863_0_0j3
  · exact n2863_0_0j4
  · exact n2863_0_0j5
  · exact n2863_0_0j6
  · exact n2863_0_0j7
  · exact n2863_0_0j8
  · exact n2863_0_0j9
  · exact n2863_0_0j10
private theorem n2864_0_0j0 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2864_0_0v (by simp) n2864_0_0t0
private theorem n2864_0_0j1 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2864_0_0v (by simp) n2864_0_0t1
private theorem n2864_0_0j2 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2864_0_0v (by simp) n2864_0_0t2
private theorem n2864_0_0j3 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2864_0_0v (by simp) n2864_0_0t3
private theorem n2864_0_0j5 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2864_0_0v (by simp) n2864_0_0t5
private theorem n2864_0_0j6 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2864_0_0v (fun _ => activeSpan124) n2864_0_0t6
private theorem n2864_0_0j7 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2864_0_0v (by simp) n2864_0_0t7
private theorem n2864_0_0j8 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2864_0_0v (by simp) n2864_0_0t8
private theorem n2864_0_0j9 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2864_0_0v (by simp) n2864_0_0t9
private theorem n2864_0_0j4 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2864_valid endpointValue2865_valid endpointPass2864_4
private theorem n2864_0_0j10 : SpanFeatureComponent (atomOwner ⟨2864,by decide⟩) 124 (⟨130917279,209715200,by decide,by decide⟩ : ℚ) (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2864_valid endpointValue2865_valid endpointPass2864_10
theorem atomReplay2864 : Numerics.SpanFeatureBounds (atomOwner ⟨2864,by decide⟩) (atomSpan ⟨2864,by decide⟩) (atomLeft ⟨2864,by decide⟩) (atomRight ⟨2864,by decide⟩) := by
  have hs : atomSpan ⟨2864,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2864,by decide⟩ = (⟨130917279,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2864,by decide⟩ = (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2864_0_0j0
  · exact n2864_0_0j1
  · exact n2864_0_0j2
  · exact n2864_0_0j3
  · exact n2864_0_0j4
  · exact n2864_0_0j5
  · exact n2864_0_0j6
  · exact n2864_0_0j7
  · exact n2864_0_0j8
  · exact n2864_0_0j9
  · exact n2864_0_0j10
private theorem n2865_0_0j0 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2865_0_0v (by simp) n2865_0_0t0
private theorem n2865_0_0j1 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2865_0_0v (by simp) n2865_0_0t1
private theorem n2865_0_0j2 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2865_0_0v (by simp) n2865_0_0t2
private theorem n2865_0_0j3 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2865_0_0v (by simp) n2865_0_0t3
private theorem n2865_0_0j5 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2865_0_0v (by simp) n2865_0_0t5
private theorem n2865_0_0j6 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2865_0_0v (fun _ => activeSpan124) n2865_0_0t6
private theorem n2865_0_0j7 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2865_0_0v (by simp) n2865_0_0t7
private theorem n2865_0_0j8 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2865_0_0v (by simp) n2865_0_0t8
private theorem n2865_0_0j9 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2865_0_0v (by simp) n2865_0_0t9
private theorem n2865_0_0j4 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2865_valid endpointValue2866_valid endpointPass2865_4
private theorem n2865_0_0j10 : SpanFeatureComponent (atomOwner ⟨2865,by decide⟩) 124 (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) (⟨55231991,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2865_valid endpointValue2866_valid endpointPass2865_10
theorem atomReplay2865 : Numerics.SpanFeatureBounds (atomOwner ⟨2865,by decide⟩) (atomSpan ⟨2865,by decide⟩) (atomLeft ⟨2865,by decide⟩) (atomRight ⟨2865,by decide⟩) := by
  have hs : atomSpan ⟨2865,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2865,by decide⟩ = (⟨1131138257,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2865,by decide⟩ = (⟨55231991,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2865_0_0j0
  · exact n2865_0_0j1
  · exact n2865_0_0j2
  · exact n2865_0_0j3
  · exact n2865_0_0j4
  · exact n2865_0_0j5
  · exact n2865_0_0j6
  · exact n2865_0_0j7
  · exact n2865_0_0j8
  · exact n2865_0_0j9
  · exact n2865_0_0j10
private theorem n2866_0_0j0 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2866_0_0v (by simp) n2866_0_0t0
private theorem n2866_0_0j1 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2866_0_0v (by simp) n2866_0_0t1
private theorem n2866_0_0j2 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2866_0_0v (by simp) n2866_0_0t2
private theorem n2866_0_0j3 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2866_0_0v (by simp) n2866_0_0t3
private theorem n2866_0_0j5 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2866_0_0v (by simp) n2866_0_0t5
private theorem n2866_0_0j6 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2866_0_0v (fun _ => activeSpan124) n2866_0_0t6
private theorem n2866_0_0j7 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2866_0_0v (by simp) n2866_0_0t7
private theorem n2866_0_0j8 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2866_0_0v (by simp) n2866_0_0t8
private theorem n2866_0_0j9 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2866_0_0v (by simp) n2866_0_0t9
private theorem n2866_0_0j4 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2866_valid endpointValue2867_valid endpointPass2866_4
private theorem n2866_0_0j10 : SpanFeatureComponent (atomOwner ⟨2866,by decide⟩) 124 (⟨55231991,88473600,by decide,by decide⟩ : ℚ) (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2866_valid endpointValue2867_valid endpointPass2866_10
theorem atomReplay2866 : Numerics.SpanFeatureBounds (atomOwner ⟨2866,by decide⟩) (atomSpan ⟨2866,by decide⟩) (atomLeft ⟨2866,by decide⟩) (atomRight ⟨2866,by decide⟩) := by
  have hs : atomSpan ⟨2866,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2866,by decide⟩ = (⟨55231991,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2866,by decide⟩ = (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2866_0_0j0
  · exact n2866_0_0j1
  · exact n2866_0_0j2
  · exact n2866_0_0j3
  · exact n2866_0_0j4
  · exact n2866_0_0j5
  · exact n2866_0_0j6
  · exact n2866_0_0j7
  · exact n2866_0_0j8
  · exact n2866_0_0j9
  · exact n2866_0_0j10
private theorem n2867_0_0j0 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2867_0_0v (by simp) n2867_0_0t0
private theorem n2867_0_0j1 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2867_0_0v (by simp) n2867_0_0t1
private theorem n2867_0_0j2 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2867_0_0v (by simp) n2867_0_0t2
private theorem n2867_0_0j3 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2867_0_0v (by simp) n2867_0_0t3
private theorem n2867_0_0j5 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2867_0_0v (by simp) n2867_0_0t5
private theorem n2867_0_0j6 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2867_0_0v (fun _ => activeSpan124) n2867_0_0t6
private theorem n2867_0_0j7 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2867_0_0v (by simp) n2867_0_0t7
private theorem n2867_0_0j8 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2867_0_0v (by simp) n2867_0_0t8
private theorem n2867_0_0j9 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2867_0_0v (by simp) n2867_0_0t9
private theorem n2867_0_0j4 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2867_valid endpointValue2868_valid endpointPass2867_4
private theorem n2867_0_0j10 : SpanFeatureComponent (atomOwner ⟨2867,by decide⟩) 124 (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2867_valid endpointValue2868_valid endpointPass2867_10
theorem atomReplay2867 : Numerics.SpanFeatureBounds (atomOwner ⟨2867,by decide⟩) (atomSpan ⟨2867,by decide⟩) (atomLeft ⟨2867,by decide⟩) (atomRight ⟨2867,by decide⟩) := by
  have hs : atomSpan ⟨2867,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2867,by decide⟩ = (⟨1047374117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2867,by decide⟩ = (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2867_0_0j0
  · exact n2867_0_0j1
  · exact n2867_0_0j2
  · exact n2867_0_0j3
  · exact n2867_0_0j4
  · exact n2867_0_0j5
  · exact n2867_0_0j6
  · exact n2867_0_0j7
  · exact n2867_0_0j8
  · exact n2867_0_0j9
  · exact n2867_0_0j10
private theorem n2868_0_0j0 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2868_0_0v (by simp) n2868_0_0t0
private theorem n2868_0_0j1 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2868_0_0v (by simp) n2868_0_0t1
private theorem n2868_0_0j2 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2868_0_0v (by simp) n2868_0_0t2
private theorem n2868_0_0j3 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2868_0_0v (by simp) n2868_0_0t3
private theorem n2868_0_0j5 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2868_0_0v (by simp) n2868_0_0t5
private theorem n2868_0_0j6 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2868_0_0v (fun _ => activeSpan124) n2868_0_0t6
private theorem n2868_0_0j7 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2868_0_0v (by simp) n2868_0_0t7
private theorem n2868_0_0j8 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2868_0_0v (by simp) n2868_0_0t8
private theorem n2868_0_0j9 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2868_0_0v (by simp) n2868_0_0t9
private theorem n2868_0_0j4 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2868_valid endpointValue2869_valid endpointPass2868_4
private theorem n2868_0_0j10 : SpanFeatureComponent (atomOwner ⟨2868,by decide⟩) 124 (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2868_valid endpointValue2869_valid endpointPass2868_10
theorem atomReplay2868 : Numerics.SpanFeatureBounds (atomOwner ⟨2868,by decide⟩) (atomSpan ⟨2868,by decide⟩) (atomLeft ⟨2868,by decide⟩) (atomRight ⟨2868,by decide⟩) := by
  have hs : atomSpan ⟨2868,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2868,by decide⟩ = (⟨706985543,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2868,by decide⟩ = (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2868_0_0j0
  · exact n2868_0_0j1
  · exact n2868_0_0j2
  · exact n2868_0_0j3
  · exact n2868_0_0j4
  · exact n2868_0_0j5
  · exact n2868_0_0j6
  · exact n2868_0_0j7
  · exact n2868_0_0j8
  · exact n2868_0_0j9
  · exact n2868_0_0j10
private theorem n2869_0_0j0 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2869_0_0v (by simp) n2869_0_0t0
private theorem n2869_0_0j1 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2869_0_0v (by simp) n2869_0_0t1
private theorem n2869_0_0j2 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2869_0_0v (by simp) n2869_0_0t2
private theorem n2869_0_0j3 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2869_0_0v (by simp) n2869_0_0t3
private theorem n2869_0_0j5 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2869_0_0v (by simp) n2869_0_0t5
private theorem n2869_0_0j6 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2869_0_0v (fun _ => activeSpan124) n2869_0_0t6
private theorem n2869_0_0j7 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2869_0_0v (by simp) n2869_0_0t7
private theorem n2869_0_0j8 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2869_0_0v (by simp) n2869_0_0t8
private theorem n2869_0_0j9 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2869_0_0v (by simp) n2869_0_0t9
private theorem n2869_0_0j4 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2869_valid endpointValue2870_valid endpointPass2869_4
private theorem n2869_0_0j10 : SpanFeatureComponent (atomOwner ⟨2869,by decide⟩) 124 (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) (⟨654631,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2869_valid endpointValue2870_valid endpointPass2869_10
theorem atomReplay2869 : Numerics.SpanFeatureBounds (atomOwner ⟨2869,by decide⟩) (atomSpan ⟨2869,by decide⟩) (atomLeft ⟨2869,by decide⟩) (atomRight ⟨2869,by decide⟩) := by
  have hs : atomSpan ⟨2869,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2869,by decide⟩ = (⟨28279741069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2869,by decide⟩ = (⟨654631,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2869_0_0j0
  · exact n2869_0_0j1
  · exact n2869_0_0j2
  · exact n2869_0_0j3
  · exact n2869_0_0j4
  · exact n2869_0_0j5
  · exact n2869_0_0j6
  · exact n2869_0_0j7
  · exact n2869_0_0j8
  · exact n2869_0_0j9
  · exact n2869_0_0j10
private theorem n2870_0_0j0 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2870_0_0v (by simp) n2870_0_0t0
private theorem n2870_0_0j1 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2870_0_0v (by simp) n2870_0_0t1
private theorem n2870_0_0j2 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2870_0_0v (by simp) n2870_0_0t2
private theorem n2870_0_0j3 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2870_0_0v (by simp) n2870_0_0t3
private theorem n2870_0_0j5 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2870_0_0v (by simp) n2870_0_0t5
private theorem n2870_0_0j6 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2870_0_0v (fun _ => activeSpan124) n2870_0_0t6
private theorem n2870_0_0j7 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2870_0_0v (by simp) n2870_0_0t7
private theorem n2870_0_0j8 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2870_0_0v (by simp) n2870_0_0t8
private theorem n2870_0_0j9 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2870_0_0v (by simp) n2870_0_0t9
private theorem n2870_0_0j4 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2870_valid endpointValue2871_valid endpointPass2870_4
private theorem n2870_0_0j10 : SpanFeatureComponent (atomOwner ⟨2870,by decide⟩) 124 (⟨654631,1048576,by decide,by decide⟩ : ℚ) (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2870_valid endpointValue2871_valid endpointPass2870_10
theorem atomReplay2870 : Numerics.SpanFeatureBounds (atomOwner ⟨2870,by decide⟩) (atomSpan ⟨2870,by decide⟩) (atomLeft ⟨2870,by decide⟩) (atomRight ⟨2870,by decide⟩) := by
  have hs : atomSpan ⟨2870,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2870,by decide⟩ = (⟨654631,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2870,by decide⟩ = (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2870_0_0j0
  · exact n2870_0_0j1
  · exact n2870_0_0j2
  · exact n2870_0_0j3
  · exact n2870_0_0j4
  · exact n2870_0_0j5
  · exact n2870_0_0j6
  · exact n2870_0_0j7
  · exact n2870_0_0j8
  · exact n2870_0_0j9
  · exact n2870_0_0j10
private theorem n2871_0_0j0 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2871_0_0v (by simp) n2871_0_0t0
private theorem n2871_0_0j1 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2871_0_0v (by simp) n2871_0_0t1
private theorem n2871_0_0j2 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2871_0_0v (by simp) n2871_0_0t2
private theorem n2871_0_0j3 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2871_0_0v (by simp) n2871_0_0t3
private theorem n2871_0_0j5 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2871_0_0v (by simp) n2871_0_0t5
private theorem n2871_0_0j6 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2871_0_0v (fun _ => activeSpan124) n2871_0_0t6
private theorem n2871_0_0j7 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2871_0_0v (by simp) n2871_0_0t7
private theorem n2871_0_0j8 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2871_0_0v (by simp) n2871_0_0t8
private theorem n2871_0_0j9 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2871_0_0v (by simp) n2871_0_0t9
private theorem n2871_0_0j4 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2871_valid endpointValue2872_valid endpointPass2871_4
private theorem n2871_0_0j10 : SpanFeatureComponent (atomOwner ⟨2871,by decide⟩) 124 (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2871_valid endpointValue2872_valid endpointPass2871_10
theorem atomReplay2871 : Numerics.SpanFeatureBounds (atomOwner ⟨2871,by decide⟩) (atomSpan ⟨2871,by decide⟩) (atomLeft ⟨2871,by decide⟩) (atomRight ⟨2871,by decide⟩) := by
  have hs : atomSpan ⟨2871,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2871,by decide⟩ = (⟨28280376107,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2871,by decide⟩ = (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2871_0_0j0
  · exact n2871_0_0j1
  · exact n2871_0_0j2
  · exact n2871_0_0j3
  · exact n2871_0_0j4
  · exact n2871_0_0j5
  · exact n2871_0_0j6
  · exact n2871_0_0j7
  · exact n2871_0_0j8
  · exact n2871_0_0j9
  · exact n2871_0_0j10
private theorem n2872_0_0j0 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2872_0_0v (by simp) n2872_0_0t0
private theorem n2872_0_0j1 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2872_0_0v (by simp) n2872_0_0t1
private theorem n2872_0_0j2 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2872_0_0v (by simp) n2872_0_0t2
private theorem n2872_0_0j3 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2872_0_0v (by simp) n2872_0_0t3
private theorem n2872_0_0j5 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2872_0_0v (by simp) n2872_0_0t5
private theorem n2872_0_0j6 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2872_0_0v (fun _ => activeSpan124) n2872_0_0t6
private theorem n2872_0_0j7 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2872_0_0v (by simp) n2872_0_0t7
private theorem n2872_0_0j8 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2872_0_0v (by simp) n2872_0_0t8
private theorem n2872_0_0j9 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2872_0_0v (by simp) n2872_0_0t9
private theorem n2872_0_0j4 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2872_valid endpointValue2873_valid endpointPass2872_4
private theorem n2872_0_0j10 : SpanFeatureComponent (atomOwner ⟨2872,by decide⟩) 124 (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) (⟨41897787,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2872_valid endpointValue2873_valid endpointPass2872_10
theorem atomReplay2872 : Numerics.SpanFeatureBounds (atomOwner ⟨2872,by decide⟩) (atomSpan ⟨2872,by decide⟩) (atomLeft ⟨2872,by decide⟩) (atomRight ⟨2872,by decide⟩) := by
  have hs : atomSpan ⟨2872,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2872,by decide⟩ = (⟨3535086473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2872,by decide⟩ = (⟨41897787,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2872_0_0j0
  · exact n2872_0_0j1
  · exact n2872_0_0j2
  · exact n2872_0_0j3
  · exact n2872_0_0j4
  · exact n2872_0_0j5
  · exact n2872_0_0j6
  · exact n2872_0_0j7
  · exact n2872_0_0j8
  · exact n2872_0_0j9
  · exact n2872_0_0j10
private theorem n2873_0_0j0 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2873_0_0v (by simp) n2873_0_0t0
private theorem n2873_0_0j1 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2873_0_0v (by simp) n2873_0_0t1
private theorem n2873_0_0j2 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2873_0_0v (by simp) n2873_0_0t2
private theorem n2873_0_0j3 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2873_0_0v (by simp) n2873_0_0t3
private theorem n2873_0_0j5 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2873_0_0v (by simp) n2873_0_0t5
private theorem n2873_0_0j6 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2873_0_0v (fun _ => activeSpan124) n2873_0_0t6
private theorem n2873_0_0j7 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2873_0_0v (by simp) n2873_0_0t7
private theorem n2873_0_0j8 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2873_0_0v (by simp) n2873_0_0t8
private theorem n2873_0_0j9 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2873_0_0v (by simp) n2873_0_0t9
private theorem n2873_0_0j4 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2873_valid endpointValue2874_valid endpointPass2873_4
private theorem n2873_0_0j10 : SpanFeatureComponent (atomOwner ⟨2873,by decide⟩) 124 (⟨41897787,67108864,by decide,by decide⟩ : ℚ) (⟨6904619,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2873_valid endpointValue2874_valid endpointPass2873_10
theorem atomReplay2873 : Numerics.SpanFeatureBounds (atomOwner ⟨2873,by decide⟩) (atomSpan ⟨2873,by decide⟩) (atomLeft ⟨2873,by decide⟩) (atomRight ⟨2873,by decide⟩) := by
  have hs : atomSpan ⟨2873,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2873,by decide⟩ = (⟨41897787,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2873,by decide⟩ = (⟨6904619,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2873_0_0j0
  · exact n2873_0_0j1
  · exact n2873_0_0j2
  · exact n2873_0_0j3
  · exact n2873_0_0j4
  · exact n2873_0_0j5
  · exact n2873_0_0j6
  · exact n2873_0_0j7
  · exact n2873_0_0j8
  · exact n2873_0_0j9
  · exact n2873_0_0j10
private theorem n2874_0_0j0 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2874_0_0v (by simp) n2874_0_0t0
private theorem n2874_0_0j1 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2874_0_0v (by simp) n2874_0_0t1
private theorem n2874_0_0j2 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2874_0_0v (by simp) n2874_0_0t2
private theorem n2874_0_0j3 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2874_0_0v (by simp) n2874_0_0t3
private theorem n2874_0_0j5 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2874_0_0v (by simp) n2874_0_0t5
private theorem n2874_0_0j6 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2874_0_0v (fun _ => activeSpan124) n2874_0_0t6
private theorem n2874_0_0j7 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2874_0_0v (by simp) n2874_0_0t7
private theorem n2874_0_0j8 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2874_0_0v (by simp) n2874_0_0t8
private theorem n2874_0_0j9 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2874_0_0v (by simp) n2874_0_0t9
private theorem n2874_0_0j4 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2874_valid endpointValue2875_valid endpointPass2874_4
private theorem n2874_0_0j10 : SpanFeatureComponent (atomOwner ⟨2874,by decide⟩) 124 (⟨6904619,11059200,by decide,by decide⟩ : ℚ) (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2874_valid endpointValue2875_valid endpointPass2874_10
theorem atomReplay2874 : Numerics.SpanFeatureBounds (atomOwner ⟨2874,by decide⟩) (atomSpan ⟨2874,by decide⟩) (atomLeft ⟨2874,by decide⟩) (atomRight ⟨2874,by decide⟩) := by
  have hs : atomSpan ⟨2874,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2874,by decide⟩ = (⟨6904619,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2874,by decide⟩ = (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2874_0_0j0
  · exact n2874_0_0j1
  · exact n2874_0_0j2
  · exact n2874_0_0j3
  · exact n2874_0_0j4
  · exact n2874_0_0j5
  · exact n2874_0_0j6
  · exact n2874_0_0j7
  · exact n2874_0_0j8
  · exact n2874_0_0j9
  · exact n2874_0_0j10
private theorem n2875_0_0j0 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2875_0_0v (by simp) n2875_0_0t0
private theorem n2875_0_0j1 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2875_0_0v (by simp) n2875_0_0t1
private theorem n2875_0_0j2 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2875_0_0v (by simp) n2875_0_0t2
private theorem n2875_0_0j3 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2875_0_0v (by simp) n2875_0_0t3
private theorem n2875_0_0j5 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2875_0_0v (by simp) n2875_0_0t5
private theorem n2875_0_0j6 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2875_0_0v (fun _ => activeSpan124) n2875_0_0t6
private theorem n2875_0_0j7 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2875_0_0v (by simp) n2875_0_0t7
private theorem n2875_0_0j8 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2875_0_0v (by simp) n2875_0_0t8
private theorem n2875_0_0j9 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2875_0_0v (by simp) n2875_0_0t9
private theorem n2875_0_0j4 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2875_valid endpointValue2876_valid endpointPass2875_4
private theorem n2875_0_0j10 : SpanFeatureComponent (atomOwner ⟨2875,by decide⟩) 124 (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) (⟨130934917,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2875_valid endpointValue2876_valid endpointPass2875_10
theorem atomReplay2875 : Numerics.SpanFeatureBounds (atomOwner ⟨2875,by decide⟩) (atomSpan ⟨2875,by decide⟩) (atomLeft ⟨2875,by decide⟩) (atomRight ⟨2875,by decide⟩) := by
  have hs : atomSpan ⟨2875,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2875,by decide⟩ = (⟨1131265255,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2875,by decide⟩ = (⟨130934917,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2875_0_0j0
  · exact n2875_0_0j1
  · exact n2875_0_0j2
  · exact n2875_0_0j3
  · exact n2875_0_0j4
  · exact n2875_0_0j5
  · exact n2875_0_0j6
  · exact n2875_0_0j7
  · exact n2875_0_0j8
  · exact n2875_0_0j9
  · exact n2875_0_0j10
private theorem n2876_0_0j0 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2876_0_0v (by simp) n2876_0_0t0
private theorem n2876_0_0j1 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2876_0_0v (by simp) n2876_0_0t1
private theorem n2876_0_0j2 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2876_0_0v (by simp) n2876_0_0t2
private theorem n2876_0_0j3 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2876_0_0v (by simp) n2876_0_0t3
private theorem n2876_0_0j5 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2876_0_0v (by simp) n2876_0_0t5
private theorem n2876_0_0j6 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2876_0_0v (fun _ => activeSpan124) n2876_0_0t6
private theorem n2876_0_0j7 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2876_0_0v (by simp) n2876_0_0t7
private theorem n2876_0_0j8 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2876_0_0v (by simp) n2876_0_0t8
private theorem n2876_0_0j9 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2876_0_0v (by simp) n2876_0_0t9
private theorem n2876_0_0j4 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2876_valid endpointValue2877_valid endpointPass2876_4
private theorem n2876_0_0j10 : SpanFeatureComponent (atomOwner ⟨2876,by decide⟩) 124 (⟨130934917,209715200,by decide,by decide⟩ : ℚ) (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2876_valid endpointValue2877_valid endpointPass2876_10
theorem atomReplay2876 : Numerics.SpanFeatureBounds (atomOwner ⟨2876,by decide⟩) (atomSpan ⟨2876,by decide⟩) (atomLeft ⟨2876,by decide⟩) (atomRight ⟨2876,by decide⟩) := by
  have hs : atomSpan ⟨2876,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2876,by decide⟩ = (⟨130934917,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2876,by decide⟩ = (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2876_0_0j0
  · exact n2876_0_0j1
  · exact n2876_0_0j2
  · exact n2876_0_0j3
  · exact n2876_0_0j4
  · exact n2876_0_0j5
  · exact n2876_0_0j6
  · exact n2876_0_0j7
  · exact n2876_0_0j8
  · exact n2876_0_0j9
  · exact n2876_0_0j10
private theorem n2877_0_0j0 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2877_0_0v (by simp) n2877_0_0t0
private theorem n2877_0_0j1 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2877_0_0v (by simp) n2877_0_0t1
private theorem n2877_0_0j2 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2877_0_0v (by simp) n2877_0_0t2
private theorem n2877_0_0j3 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2877_0_0v (by simp) n2877_0_0t3
private theorem n2877_0_0j5 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2877_0_0v (by simp) n2877_0_0t5
private theorem n2877_0_0j6 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2877_0_0v (fun _ => activeSpan124) n2877_0_0t6
private theorem n2877_0_0j7 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2877_0_0v (by simp) n2877_0_0t7
private theorem n2877_0_0j8 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2877_0_0v (by simp) n2877_0_0t8
private theorem n2877_0_0j9 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2877_0_0v (by simp) n2877_0_0t9
private theorem n2877_0_0j4 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2877_valid endpointValue2878_valid endpointPass2877_4
private theorem n2877_0_0j10 : SpanFeatureComponent (atomOwner ⟨2877,by decide⟩) 124 (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) (⟨88382999,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2877_valid endpointValue2878_valid endpointPass2877_10
theorem atomReplay2877 : Numerics.SpanFeatureBounds (atomOwner ⟨2877,by decide⟩) (atomSpan ⟨2877,by decide⟩) (atomLeft ⟨2877,by decide⟩) (atomRight ⟨2877,by decide⟩) := by
  have hs : atomSpan ⟨2877,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2877,by decide⟩ = (⟨28282251509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2877,by decide⟩ = (⟨88382999,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2877_0_0j0
  · exact n2877_0_0j1
  · exact n2877_0_0j2
  · exact n2877_0_0j3
  · exact n2877_0_0j4
  · exact n2877_0_0j5
  · exact n2877_0_0j6
  · exact n2877_0_0j7
  · exact n2877_0_0j8
  · exact n2877_0_0j9
  · exact n2877_0_0j10
private theorem n2878_0_0j0 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2878_0_0v (by simp) n2878_0_0t0
private theorem n2878_0_0j1 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2878_0_0v (by simp) n2878_0_0t1
private theorem n2878_0_0j2 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2878_0_0v (by simp) n2878_0_0t2
private theorem n2878_0_0j3 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2878_0_0v (by simp) n2878_0_0t3
private theorem n2878_0_0j5 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2878_0_0v (by simp) n2878_0_0t5
private theorem n2878_0_0j6 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2878_0_0v (fun _ => activeSpan124) n2878_0_0t6
private theorem n2878_0_0j7 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2878_0_0v (by simp) n2878_0_0t7
private theorem n2878_0_0j8 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2878_0_0v (by simp) n2878_0_0t8
private theorem n2878_0_0j9 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2878_0_0v (by simp) n2878_0_0t9
private theorem n2878_0_0j4 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2878_valid endpointValue2879_valid endpointPass2878_4
private theorem n2878_0_0j10 : SpanFeatureComponent (atomOwner ⟨2878,by decide⟩) 124 (⟨88382999,141557760,by decide,by decide⟩ : ℚ) (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2878_valid endpointValue2879_valid endpointPass2878_10
theorem atomReplay2878 : Numerics.SpanFeatureBounds (atomOwner ⟨2878,by decide⟩) (atomSpan ⟨2878,by decide⟩) (atomLeft ⟨2878,by decide⟩) (atomRight ⟨2878,by decide⟩) := by
  have hs : atomSpan ⟨2878,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2878,by decide⟩ = (⟨88382999,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2878,by decide⟩ = (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2878_0_0j0
  · exact n2878_0_0j1
  · exact n2878_0_0j2
  · exact n2878_0_0j3
  · exact n2878_0_0j4
  · exact n2878_0_0j5
  · exact n2878_0_0j6
  · exact n2878_0_0j7
  · exact n2878_0_0j8
  · exact n2878_0_0j9
  · exact n2878_0_0j10
private theorem n2879_0_0j0 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2879_0_0v (by simp) n2879_0_0t0
private theorem n2879_0_0j1 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2879_0_0v (by simp) n2879_0_0t1
private theorem n2879_0_0j2 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2879_0_0v (by simp) n2879_0_0t2
private theorem n2879_0_0j3 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2879_0_0v (by simp) n2879_0_0t3
private theorem n2879_0_0j5 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2879_0_0v (by simp) n2879_0_0t5
private theorem n2879_0_0j6 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2879_0_0v (fun _ => activeSpan124) n2879_0_0t6
private theorem n2879_0_0j7 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2879_0_0v (by simp) n2879_0_0t7
private theorem n2879_0_0j8 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2879_0_0v (by simp) n2879_0_0t8
private theorem n2879_0_0j9 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2879_0_0v (by simp) n2879_0_0t9
private theorem n2879_0_0j4 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2879_valid endpointValue2880_valid endpointPass2879_4
private theorem n2879_0_0j10 : SpanFeatureComponent (atomOwner ⟨2879,by decide⟩) 124 (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) (⟨141415861,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2879_valid endpointValue2880_valid endpointPass2879_10
theorem atomReplay2879 : Numerics.SpanFeatureBounds (atomOwner ⟨2879,by decide⟩) (atomSpan ⟨2879,by decide⟩) (atomLeft ⟨2879,by decide⟩) (atomRight ⟨2879,by decide⟩) := by
  have hs : atomSpan ⟨2879,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2879,by decide⟩ = (⟨1047513577,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2879,by decide⟩ = (⟨141415861,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2879_0_0j0
  · exact n2879_0_0j1
  · exact n2879_0_0j2
  · exact n2879_0_0j3
  · exact n2879_0_0j4
  · exact n2879_0_0j5
  · exact n2879_0_0j6
  · exact n2879_0_0j7
  · exact n2879_0_0j8
  · exact n2879_0_0j9
  · exact n2879_0_0j10

theorem replayPart89 : CoversIndices AtomReplayed 2848 2880 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2848 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2848
  · intro h
    exact atomReplay2849
  · intro h
    exact atomReplay2850
  · intro h
    exact atomReplay2851
  · intro h
    exact atomReplay2852
  · intro h
    exact atomReplay2853
  · intro h
    exact atomReplay2854
  · intro h
    exact atomReplay2855
  · intro h
    exact atomReplay2856
  · intro h
    exact atomReplay2857
  · intro h
    exact atomReplay2858
  · intro h
    exact atomReplay2859
  · intro h
    exact atomReplay2860
  · intro h
    exact atomReplay2861
  · intro h
    exact atomReplay2862
  · intro h
    exact atomReplay2863
  · intro h
    exact atomReplay2864
  · intro h
    exact atomReplay2865
  · intro h
    exact atomReplay2866
  · intro h
    exact atomReplay2867
  · intro h
    exact atomReplay2868
  · intro h
    exact atomReplay2869
  · intro h
    exact atomReplay2870
  · intro h
    exact atomReplay2871
  · intro h
    exact atomReplay2872
  · intro h
    exact atomReplay2873
  · intro h
    exact atomReplay2874
  · intro h
    exact atomReplay2875
  · intro h
    exact atomReplay2876
  · intro h
    exact atomReplay2877
  · intro h
    exact atomReplay2878
  · intro h
    exact atomReplay2879
end Frankl.CertificateFeature
