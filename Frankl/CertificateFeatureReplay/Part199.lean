import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part199
import Frankl.CertificateFeatureReplay.Part197
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6368_0_0j0 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6368_0_0v (by simp) n6368_0_0t0
private theorem n6368_0_0j1 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6368_0_0v (by simp) n6368_0_0t1
private theorem n6368_0_0j2 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6368_0_0v (by simp) n6368_0_0t2
private theorem n6368_0_0j3 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6368_0_0v (by simp) n6368_0_0t3
private theorem n6368_0_0j5 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6368_0_0v (by simp) n6368_0_0t5
private theorem n6368_0_0j6 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6368_0_0v (fun _ => activeSpan130) n6368_0_0t6
private theorem n6368_0_0j7 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6368_0_0v (by simp) n6368_0_0t7
private theorem n6368_0_0j8 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6368_0_0v (by simp) n6368_0_0t8
private theorem n6368_0_0j9 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6368_0_0v (by simp) n6368_0_0t9
private theorem n6368_0_0j4 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6368_valid endpointValue6369_valid endpointPass6368_4
private theorem n6368_0_0j10 : SpanFeatureComponent (atomOwner ⟨6368,by decide⟩) 130 (⟨3416747,5242880,by decide,by decide⟩ : ℚ) (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6368_valid endpointValue6369_valid endpointPass6368_10
theorem atomReplay6368 : Numerics.SpanFeatureBounds (atomOwner ⟨6368,by decide⟩) (atomSpan ⟨6368,by decide⟩) (atomLeft ⟨6368,by decide⟩) (atomRight ⟨6368,by decide⟩) := by
  have hs : atomSpan ⟨6368,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6368,by decide⟩ = (⟨3416747,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6368,by decide⟩ = (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6368_0_0j0
  · exact n6368_0_0j1
  · exact n6368_0_0j2
  · exact n6368_0_0j3
  · exact n6368_0_0j4
  · exact n6368_0_0j5
  · exact n6368_0_0j6
  · exact n6368_0_0j7
  · exact n6368_0_0j8
  · exact n6368_0_0j9
  · exact n6368_0_0j10
private theorem n6369_0_0j0 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6369_0_0v (by simp) n6369_0_0t0
private theorem n6369_0_0j1 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6369_0_0v (by simp) n6369_0_0t1
private theorem n6369_0_0j2 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6369_0_0v (by simp) n6369_0_0t2
private theorem n6369_0_0j3 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6369_0_0v (by simp) n6369_0_0t3
private theorem n6369_0_0j5 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6369_0_0v (by simp) n6369_0_0t5
private theorem n6369_0_0j6 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6369_0_0v (fun _ => activeSpan130) n6369_0_0t6
private theorem n6369_0_0j7 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6369_0_0v (by simp) n6369_0_0t7
private theorem n6369_0_0j8 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6369_0_0v (by simp) n6369_0_0t8
private theorem n6369_0_0j9 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6369_0_0v (by simp) n6369_0_0t9
private theorem n6369_0_0j4 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6369_valid endpointValue6370_valid endpointPass6369_4
private theorem n6369_0_0j10 : SpanFeatureComponent (atomOwner ⟨6369,by decide⟩) 130 (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6369_valid endpointValue6370_valid endpointPass6369_10
theorem atomReplay6369 : Numerics.SpanFeatureBounds (atomOwner ⟨6369,by decide⟩) (atomSpan ⟨6369,by decide⟩) (atomLeft ⟨6369,by decide⟩) (atomRight ⟨6369,by decide⟩) := by
  have hs : atomSpan ⟨6369,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6369,by decide⟩ = (⟨29521115531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6369,by decide⟩ = (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6369_0_0j0
  · exact n6369_0_0j1
  · exact n6369_0_0j2
  · exact n6369_0_0j3
  · exact n6369_0_0j4
  · exact n6369_0_0j5
  · exact n6369_0_0j6
  · exact n6369_0_0j7
  · exact n6369_0_0j8
  · exact n6369_0_0j9
  · exact n6369_0_0j10
private theorem n6370_0_0j0 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6370_0_0v (by simp) n6370_0_0t0
private theorem n6370_0_0j1 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6370_0_0v (by simp) n6370_0_0t1
private theorem n6370_0_0j2 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6370_0_0v (by simp) n6370_0_0t2
private theorem n6370_0_0j3 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6370_0_0v (by simp) n6370_0_0t3
private theorem n6370_0_0j5 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6370_0_0v (by simp) n6370_0_0t5
private theorem n6370_0_0j6 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6370_0_0v (fun _ => activeSpan130) n6370_0_0t6
private theorem n6370_0_0j7 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6370_0_0v (by simp) n6370_0_0t7
private theorem n6370_0_0j8 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6370_0_0v (by simp) n6370_0_0t8
private theorem n6370_0_0j9 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6370_0_0v (by simp) n6370_0_0t9
private theorem n6370_0_0j4 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6370_valid endpointValue6371_valid endpointPass6370_4
private theorem n6370_0_0j10 : SpanFeatureComponent (atomOwner ⟨6370,by decide⟩) 130 (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6370_valid endpointValue6371_valid endpointPass6370_10
theorem atomReplay6370 : Numerics.SpanFeatureBounds (atomOwner ⟨6370,by decide⟩) (atomSpan ⟨6370,by decide⟩) (atomLeft ⟨6370,by decide⟩) (atomRight ⟨6370,by decide⟩) := by
  have hs : atomSpan ⟨6370,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6370,by decide⟩ = (⟨738038437,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6370,by decide⟩ = (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6370_0_0j0
  · exact n6370_0_0j1
  · exact n6370_0_0j2
  · exact n6370_0_0j3
  · exact n6370_0_0j4
  · exact n6370_0_0j5
  · exact n6370_0_0j6
  · exact n6370_0_0j7
  · exact n6370_0_0j8
  · exact n6370_0_0j9
  · exact n6370_0_0j10
private theorem n6371_0_0j0 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6371_0_0v (by simp) n6371_0_0t0
private theorem n6371_0_0j1 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6371_0_0v (by simp) n6371_0_0t1
private theorem n6371_0_0j2 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6371_0_0v (by simp) n6371_0_0t2
private theorem n6371_0_0j3 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6371_0_0v (by simp) n6371_0_0t3
private theorem n6371_0_0j5 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6371_0_0v (by simp) n6371_0_0t5
private theorem n6371_0_0j6 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6371_0_0v (fun _ => activeSpan130) n6371_0_0t6
private theorem n6371_0_0j7 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6371_0_0v (by simp) n6371_0_0t7
private theorem n6371_0_0j8 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6371_0_0v (by simp) n6371_0_0t8
private theorem n6371_0_0j9 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6371_0_0v (by simp) n6371_0_0t9
private theorem n6371_0_0j4 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6371_valid endpointValue6372_valid endpointPass6371_4
private theorem n6371_0_0j10 : SpanFeatureComponent (atomOwner ⟨6371,by decide⟩) 130 (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) (⟨7207613,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6371_valid endpointValue6372_valid endpointPass6371_10
theorem atomReplay6371 : Numerics.SpanFeatureBounds (atomOwner ⟨6371,by decide⟩) (atomSpan ⟨6371,by decide⟩) (atomLeft ⟨6371,by decide⟩) (atomRight ⟨6371,by decide⟩) := by
  have hs : atomSpan ⟨6371,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6371,by decide⟩ = (⟨1093405923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6371,by decide⟩ = (⟨7207613,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6371_0_0j0
  · exact n6371_0_0j1
  · exact n6371_0_0j2
  · exact n6371_0_0j3
  · exact n6371_0_0j4
  · exact n6371_0_0j5
  · exact n6371_0_0j6
  · exact n6371_0_0j7
  · exact n6371_0_0j8
  · exact n6371_0_0j9
  · exact n6371_0_0j10
private theorem n6372_0_0j0 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6372_0_0v (by simp) n6372_0_0t0
private theorem n6372_0_0j1 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6372_0_0v (by simp) n6372_0_0t1
private theorem n6372_0_0j2 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6372_0_0v (by simp) n6372_0_0t2
private theorem n6372_0_0j3 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6372_0_0v (by simp) n6372_0_0t3
private theorem n6372_0_0j5 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6372_0_0v (by simp) n6372_0_0t5
private theorem n6372_0_0j6 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6372_0_0v (fun _ => activeSpan130) n6372_0_0t6
private theorem n6372_0_0j7 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6372_0_0v (by simp) n6372_0_0t7
private theorem n6372_0_0j8 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6372_0_0v (by simp) n6372_0_0t8
private theorem n6372_0_0j9 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6372_0_0v (by simp) n6372_0_0t9
private theorem n6372_0_0j4 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6372_valid endpointValue6373_valid endpointPass6372_4
private theorem n6372_0_0j10 : SpanFeatureComponent (atomOwner ⟨6372,by decide⟩) 130 (⟨7207613,11059200,by decide,by decide⟩ : ℚ) (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6372_valid endpointValue6373_valid endpointPass6372_10
theorem atomReplay6372 : Numerics.SpanFeatureBounds (atomOwner ⟨6372,by decide⟩) (atomSpan ⟨6372,by decide⟩) (atomLeft ⟨6372,by decide⟩) (atomRight ⟨6372,by decide⟩) := by
  have hs : atomSpan ⟨6372,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6372,by decide⟩ = (⟨7207613,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6372,by decide⟩ = (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6372_0_0j0
  · exact n6372_0_0j1
  · exact n6372_0_0j2
  · exact n6372_0_0j3
  · exact n6372_0_0j4
  · exact n6372_0_0j5
  · exact n6372_0_0j6
  · exact n6372_0_0j7
  · exact n6372_0_0j8
  · exact n6372_0_0j9
  · exact n6372_0_0j10
private theorem n6373_0_0j0 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6373_0_0v (by simp) n6373_0_0t0
private theorem n6373_0_0j1 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6373_0_0v (by simp) n6373_0_0t1
private theorem n6373_0_0j2 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6373_0_0v (by simp) n6373_0_0t2
private theorem n6373_0_0j3 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6373_0_0v (by simp) n6373_0_0t3
private theorem n6373_0_0j5 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6373_0_0v (by simp) n6373_0_0t5
private theorem n6373_0_0j6 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6373_0_0v (fun _ => activeSpan130) n6373_0_0t6
private theorem n6373_0_0j7 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6373_0_0v (by simp) n6373_0_0t7
private theorem n6373_0_0j8 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6373_0_0v (by simp) n6373_0_0t8
private theorem n6373_0_0j9 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6373_0_0v (by simp) n6373_0_0t9
private theorem n6373_0_0j4 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6373_valid endpointValue6374_valid endpointPass6373_4
private theorem n6373_0_0j10 : SpanFeatureComponent (atomOwner ⟨6373,by decide⟩) 130 (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) (⟨136681621,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6373_valid endpointValue6374_valid endpointPass6373_10
theorem atomReplay6373 : Numerics.SpanFeatureBounds (atomOwner ⟨6373,by decide⟩) (atomSpan ⟨6373,by decide⟩) (atomLeft ⟨6373,by decide⟩) (atomRight ⟨6373,by decide⟩) := by
  have hs : atomSpan ⟨6373,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6373,by decide⟩ = (⟨5904561251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6373,by decide⟩ = (⟨136681621,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6373_0_0j0
  · exact n6373_0_0j1
  · exact n6373_0_0j2
  · exact n6373_0_0j3
  · exact n6373_0_0j4
  · exact n6373_0_0j5
  · exact n6373_0_0j6
  · exact n6373_0_0j7
  · exact n6373_0_0j8
  · exact n6373_0_0j9
  · exact n6373_0_0j10
private theorem n6374_0_0j0 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6374_0_0v (by simp) n6374_0_0t0
private theorem n6374_0_0j1 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6374_0_0v (by simp) n6374_0_0t1
private theorem n6374_0_0j2 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6374_0_0v (by simp) n6374_0_0t2
private theorem n6374_0_0j3 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6374_0_0v (by simp) n6374_0_0t3
private theorem n6374_0_0j5 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6374_0_0v (by simp) n6374_0_0t5
private theorem n6374_0_0j6 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6374_0_0v (fun _ => activeSpan130) n6374_0_0t6
private theorem n6374_0_0j7 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6374_0_0v (by simp) n6374_0_0t7
private theorem n6374_0_0j8 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6374_0_0v (by simp) n6374_0_0t8
private theorem n6374_0_0j9 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6374_0_0v (by simp) n6374_0_0t9
private theorem n6374_0_0j4 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6374_valid endpointValue6375_valid endpointPass6374_4
private theorem n6374_0_0j10 : SpanFeatureComponent (atomOwner ⟨6374,by decide⟩) 130 (⟨136681621,209715200,by decide,by decide⟩ : ℚ) (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6374_valid endpointValue6375_valid endpointPass6374_10
theorem atomReplay6374 : Numerics.SpanFeatureBounds (atomOwner ⟨6374,by decide⟩) (atomSpan ⟨6374,by decide⟩) (atomLeft ⟨6374,by decide⟩) (atomRight ⟨6374,by decide⟩) := by
  have hs : atomSpan ⟨6374,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6374,by decide⟩ = (⟨136681621,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6374,by decide⟩ = (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6374_0_0j0
  · exact n6374_0_0j1
  · exact n6374_0_0j2
  · exact n6374_0_0j3
  · exact n6374_0_0j4
  · exact n6374_0_0j5
  · exact n6374_0_0j6
  · exact n6374_0_0j7
  · exact n6374_0_0j8
  · exact n6374_0_0j9
  · exact n6374_0_0j10
private theorem n6375_0_0j0 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6375_0_0v (by simp) n6375_0_0t0
private theorem n6375_0_0j1 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6375_0_0v (by simp) n6375_0_0t1
private theorem n6375_0_0j2 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6375_0_0v (by simp) n6375_0_0t2
private theorem n6375_0_0j3 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6375_0_0v (by simp) n6375_0_0t3
private theorem n6375_0_0j5 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6375_0_0v (by simp) n6375_0_0t5
private theorem n6375_0_0j6 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6375_0_0v (fun _ => activeSpan130) n6375_0_0t6
private theorem n6375_0_0j7 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6375_0_0v (by simp) n6375_0_0t7
private theorem n6375_0_0j8 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6375_0_0v (by simp) n6375_0_0t8
private theorem n6375_0_0j9 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6375_0_0v (by simp) n6375_0_0t9
private theorem n6375_0_0j4 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6375_valid endpointValue6376_valid endpointPass6375_4
private theorem n6375_0_0j10 : SpanFeatureComponent (atomOwner ⟨6375,by decide⟩) 130 (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) (⟨461313739,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6375_valid endpointValue6376_valid endpointPass6375_10
theorem atomReplay6375 : Numerics.SpanFeatureBounds (atomOwner ⟨6375,by decide⟩) (atomSpan ⟨6375,by decide⟩) (atomLeft ⟨6375,by decide⟩) (atomRight ⟨6375,by decide⟩) := by
  have hs : atomSpan ⟨6375,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6375,by decide⟩ = (⟨5904730897,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6375,by decide⟩ = (⟨461313739,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6375_0_0j0
  · exact n6375_0_0j1
  · exact n6375_0_0j2
  · exact n6375_0_0j3
  · exact n6375_0_0j4
  · exact n6375_0_0j5
  · exact n6375_0_0j6
  · exact n6375_0_0j7
  · exact n6375_0_0j8
  · exact n6375_0_0j9
  · exact n6375_0_0j10
private theorem n6376_0_0j0 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6376_0_0v (by simp) n6376_0_0t0
private theorem n6376_0_0j1 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6376_0_0v (by simp) n6376_0_0t1
private theorem n6376_0_0j2 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6376_0_0v (by simp) n6376_0_0t2
private theorem n6376_0_0j3 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6376_0_0v (by simp) n6376_0_0t3
private theorem n6376_0_0j5 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6376_0_0v (by simp) n6376_0_0t5
private theorem n6376_0_0j6 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6376_0_0v (fun _ => activeSpan130) n6376_0_0t6
private theorem n6376_0_0j7 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6376_0_0v (by simp) n6376_0_0t7
private theorem n6376_0_0j8 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6376_0_0v (by simp) n6376_0_0t8
private theorem n6376_0_0j9 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6376_0_0v (by simp) n6376_0_0t9
private theorem n6376_0_0j4 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6376_valid endpointValue6377_valid endpointPass6376_4
private theorem n6376_0_0j10 : SpanFeatureComponent (atomOwner ⟨6376,by decide⟩) 130 (⟨461313739,707788800,by decide,by decide⟩ : ℚ) (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6376_valid endpointValue6377_valid endpointPass6376_10
theorem atomReplay6376 : Numerics.SpanFeatureBounds (atomOwner ⟨6376,by decide⟩) (atomSpan ⟨6376,by decide⟩) (atomLeft ⟨6376,by decide⟩) (atomRight ⟨6376,by decide⟩) := by
  have hs : atomSpan ⟨6376,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6376,by decide⟩ = (⟨461313739,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6376,by decide⟩ = (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6376_0_0j0
  · exact n6376_0_0j1
  · exact n6376_0_0j2
  · exact n6376_0_0j3
  · exact n6376_0_0j4
  · exact n6376_0_0j5
  · exact n6376_0_0j6
  · exact n6376_0_0j7
  · exact n6376_0_0j8
  · exact n6376_0_0j9
  · exact n6376_0_0j10
private theorem n6377_0_0j0 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6377_0_0v (by simp) n6377_0_0t0
private theorem n6377_0_0j1 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6377_0_0v (by simp) n6377_0_0t1
private theorem n6377_0_0j2 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6377_0_0v (by simp) n6377_0_0t2
private theorem n6377_0_0j3 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6377_0_0v (by simp) n6377_0_0t3
private theorem n6377_0_0j5 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6377_0_0v (by simp) n6377_0_0t5
private theorem n6377_0_0j6 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6377_0_0v (fun _ => activeSpan130) n6377_0_0t6
private theorem n6377_0_0j7 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6377_0_0v (by simp) n6377_0_0t7
private theorem n6377_0_0j8 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6377_0_0v (by simp) n6377_0_0t8
private theorem n6377_0_0j9 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6377_0_0v (by simp) n6377_0_0t9
private theorem n6377_0_0j4 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6377_valid endpointValue6378_valid endpointPass6377_4
private theorem n6377_0_0j10 : SpanFeatureComponent (atomOwner ⟨6377,by decide⟩) 130 (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6377_valid endpointValue6378_valid endpointPass6377_10
theorem atomReplay6377 : Numerics.SpanFeatureBounds (atomOwner ⟨6377,by decide⟩) (atomSpan ⟨6377,by decide⟩) (atomLeft ⟨6377,by decide⟩) (atomRight ⟨6377,by decide⟩) := by
  have hs : atomSpan ⟨6377,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6377,by decide⟩ = (⟨1093500169,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6377,by decide⟩ = (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6377_0_0j0
  · exact n6377_0_0j1
  · exact n6377_0_0j2
  · exact n6377_0_0j3
  · exact n6377_0_0j4
  · exact n6377_0_0j5
  · exact n6377_0_0j6
  · exact n6377_0_0j7
  · exact n6377_0_0j8
  · exact n6377_0_0j9
  · exact n6377_0_0j10
private theorem n6378_0_0j0 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6378_0_0v (by simp) n6378_0_0t0
private theorem n6378_0_0j1 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6378_0_0v (by simp) n6378_0_0t1
private theorem n6378_0_0j2 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6378_0_0v (by simp) n6378_0_0t2
private theorem n6378_0_0j3 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6378_0_0v (by simp) n6378_0_0t3
private theorem n6378_0_0j5 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6378_0_0v (by simp) n6378_0_0t5
private theorem n6378_0_0j6 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6378_0_0v (fun _ => activeSpan130) n6378_0_0t6
private theorem n6378_0_0j7 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6378_0_0v (by simp) n6378_0_0t7
private theorem n6378_0_0j8 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6378_0_0v (by simp) n6378_0_0t8
private theorem n6378_0_0j9 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6378_0_0v (by simp) n6378_0_0t9
private theorem n6378_0_0j4 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6378_valid endpointValue6379_valid endpointPass6378_4
private theorem n6378_0_0j10 : SpanFeatureComponent (atomOwner ⟨6378,by decide⟩) 130 (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6378_valid endpointValue6379_valid endpointPass6378_10
theorem atomReplay6378 : Numerics.SpanFeatureBounds (atomOwner ⟨6378,by decide⟩) (atomSpan ⟨6378,by decide⟩) (atomLeft ⟨6378,by decide⟩) (atomRight ⟨6378,by decide⟩) := by
  have hs : atomSpan ⟨6378,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6378,by decide⟩ = (⟨738123257,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6378,by decide⟩ = (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6378_0_0j0
  · exact n6378_0_0j1
  · exact n6378_0_0j2
  · exact n6378_0_0j3
  · exact n6378_0_0j4
  · exact n6378_0_0j5
  · exact n6378_0_0j6
  · exact n6378_0_0j7
  · exact n6378_0_0j8
  · exact n6378_0_0j9
  · exact n6378_0_0j10
private theorem n6379_0_0j0 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6379_0_0v (by simp) n6379_0_0t0
private theorem n6379_0_0j1 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6379_0_0v (by simp) n6379_0_0t1
private theorem n6379_0_0j2 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6379_0_0v (by simp) n6379_0_0t2
private theorem n6379_0_0j3 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6379_0_0v (by simp) n6379_0_0t3
private theorem n6379_0_0j5 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6379_0_0v (by simp) n6379_0_0t5
private theorem n6379_0_0j6 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6379_0_0v (fun _ => activeSpan130) n6379_0_0t6
private theorem n6379_0_0j7 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6379_0_0v (by simp) n6379_0_0t7
private theorem n6379_0_0j8 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6379_0_0v (by simp) n6379_0_0t8
private theorem n6379_0_0j9 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6379_0_0v (by simp) n6379_0_0t9
private theorem n6379_0_0j4 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6379_valid endpointValue6380_valid endpointPass6379_4
private theorem n6379_0_0j10 : SpanFeatureComponent (atomOwner ⟨6379,by decide⟩) 130 (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) (⟨427167,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6379_valid endpointValue6380_valid endpointPass6379_10
theorem atomReplay6379 : Numerics.SpanFeatureBounds (atomOwner ⟨6379,by decide⟩) (atomSpan ⟨6379,by decide⟩) (atomLeft ⟨6379,by decide⟩) (atomRight ⟨6379,by decide⟩) := by
  have hs : atomSpan ⟨6379,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6379,by decide⟩ = (⟨29525356441,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6379,by decide⟩ = (⟨427167,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6379_0_0j0
  · exact n6379_0_0j1
  · exact n6379_0_0j2
  · exact n6379_0_0j3
  · exact n6379_0_0j4
  · exact n6379_0_0j5
  · exact n6379_0_0j6
  · exact n6379_0_0j7
  · exact n6379_0_0j8
  · exact n6379_0_0j9
  · exact n6379_0_0j10
private theorem n6380_0_0j0 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6380_0_0v (by simp) n6380_0_0t0
private theorem n6380_0_0j1 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6380_0_0v (by simp) n6380_0_0t1
private theorem n6380_0_0j2 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6380_0_0v (by simp) n6380_0_0t2
private theorem n6380_0_0j3 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6380_0_0v (by simp) n6380_0_0t3
private theorem n6380_0_0j5 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6380_0_0v (by simp) n6380_0_0t5
private theorem n6380_0_0j6 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6380_0_0v (fun _ => activeSpan130) n6380_0_0t6
private theorem n6380_0_0j7 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6380_0_0v (by simp) n6380_0_0t7
private theorem n6380_0_0j8 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6380_0_0v (by simp) n6380_0_0t8
private theorem n6380_0_0j9 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6380_0_0v (by simp) n6380_0_0t9
private theorem n6380_0_0j4 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6380_valid endpointValue6381_valid endpointPass6380_4
private theorem n6380_0_0j10 : SpanFeatureComponent (atomOwner ⟨6380,by decide⟩) 130 (⟨427167,655360,by decide,by decide⟩ : ℚ) (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6380_valid endpointValue6381_valid endpointPass6380_10
theorem atomReplay6380 : Numerics.SpanFeatureBounds (atomOwner ⟨6380,by decide⟩) (atomSpan ⟨6380,by decide⟩) (atomLeft ⟨6380,by decide⟩) (atomRight ⟨6380,by decide⟩) := by
  have hs : atomSpan ⟨6380,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6380,by decide⟩ = (⟨427167,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6380,by decide⟩ = (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6380_0_0j0
  · exact n6380_0_0j1
  · exact n6380_0_0j2
  · exact n6380_0_0j3
  · exact n6380_0_0j4
  · exact n6380_0_0j5
  · exact n6380_0_0j6
  · exact n6380_0_0j7
  · exact n6380_0_0j8
  · exact n6380_0_0j9
  · exact n6380_0_0j10
private theorem n6381_0_0j0 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6381_0_0v (by simp) n6381_0_0t0
private theorem n6381_0_0j1 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6381_0_0v (by simp) n6381_0_0t1
private theorem n6381_0_0j2 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6381_0_0v (by simp) n6381_0_0t2
private theorem n6381_0_0j3 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6381_0_0v (by simp) n6381_0_0t3
private theorem n6381_0_0j5 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6381_0_0v (by simp) n6381_0_0t5
private theorem n6381_0_0j6 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6381_0_0v (fun _ => activeSpan130) n6381_0_0t6
private theorem n6381_0_0j7 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6381_0_0v (by simp) n6381_0_0t7
private theorem n6381_0_0j8 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6381_0_0v (by simp) n6381_0_0t8
private theorem n6381_0_0j9 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6381_0_0v (by simp) n6381_0_0t9
private theorem n6381_0_0j4 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6381_valid endpointValue6382_valid endpointPass6381_4
private theorem n6381_0_0j10 : SpanFeatureComponent (atomOwner ⟨6381,by decide⟩) 130 (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6381_valid endpointValue6382_valid endpointPass6381_10
theorem atomReplay6381 : Numerics.SpanFeatureBounds (atomOwner ⟨6381,by decide⟩) (atomSpan ⟨6381,by decide⟩) (atomLeft ⟨6381,by decide⟩) (atomRight ⟨6381,by decide⟩) := by
  have hs : atomSpan ⟨6381,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6381,by decide⟩ = (⟨29526210071,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6381,by decide⟩ = (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6381_0_0j0
  · exact n6381_0_0j1
  · exact n6381_0_0j2
  · exact n6381_0_0j3
  · exact n6381_0_0j4
  · exact n6381_0_0j5
  · exact n6381_0_0j6
  · exact n6381_0_0j7
  · exact n6381_0_0j8
  · exact n6381_0_0j9
  · exact n6381_0_0j10
private theorem n6382_0_0j0 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6382_0_0v (by simp) n6382_0_0t0
private theorem n6382_0_0j1 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6382_0_0v (by simp) n6382_0_0t1
private theorem n6382_0_0j2 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6382_0_0v (by simp) n6382_0_0t2
private theorem n6382_0_0j3 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6382_0_0v (by simp) n6382_0_0t3
private theorem n6382_0_0j5 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6382_0_0v (by simp) n6382_0_0t5
private theorem n6382_0_0j6 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6382_0_0v (fun _ => activeSpan130) n6382_0_0t6
private theorem n6382_0_0j7 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6382_0_0v (by simp) n6382_0_0t7
private theorem n6382_0_0j8 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6382_0_0v (by simp) n6382_0_0t8
private theorem n6382_0_0j9 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6382_0_0v (by simp) n6382_0_0t9
private theorem n6382_0_0j4 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6382_valid endpointValue6383_valid endpointPass6382_4
private theorem n6382_0_0j10 : SpanFeatureComponent (atomOwner ⟨6382,by decide⟩) 130 (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) (⟨218719003,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6382_valid endpointValue6383_valid endpointPass6382_10
theorem atomReplay6382 : Numerics.SpanFeatureBounds (atomOwner ⟨6382,by decide⟩) (atomSpan ⟨6382,by decide⟩) (atomLeft ⟨6382,by decide⟩) (atomRight ⟨6382,by decide⟩) := by
  have hs : atomSpan ⟨6382,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6382,by decide⟩ = (⟨3690829691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6382,by decide⟩ = (⟨218719003,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6382_0_0j0
  · exact n6382_0_0j1
  · exact n6382_0_0j2
  · exact n6382_0_0j3
  · exact n6382_0_0j4
  · exact n6382_0_0j5
  · exact n6382_0_0j6
  · exact n6382_0_0j7
  · exact n6382_0_0j8
  · exact n6382_0_0j9
  · exact n6382_0_0j10
private theorem n6383_0_0j0 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6383_0_0v (by simp) n6383_0_0t0
private theorem n6383_0_0j1 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6383_0_0v (by simp) n6383_0_0t1
private theorem n6383_0_0j2 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6383_0_0v (by simp) n6383_0_0t2
private theorem n6383_0_0j3 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6383_0_0v (by simp) n6383_0_0t3
private theorem n6383_0_0j5 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6383_0_0v (by simp) n6383_0_0t5
private theorem n6383_0_0j6 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6383_0_0v (fun _ => activeSpan130) n6383_0_0t6
private theorem n6383_0_0j7 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6383_0_0v (by simp) n6383_0_0t7
private theorem n6383_0_0j8 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6383_0_0v (by simp) n6383_0_0t8
private theorem n6383_0_0j9 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6383_0_0v (by simp) n6383_0_0t9
private theorem n6383_0_0j4 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6383_valid endpointValue6384_valid endpointPass6383_4
private theorem n6383_0_0j10 : SpanFeatureComponent (atomOwner ⟨6383,by decide⟩) 130 (⟨218719003,335544320,by decide,by decide⟩ : ℚ) (⟨461367089,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6383_valid endpointValue6384_valid endpointPass6383_10
theorem atomReplay6383 : Numerics.SpanFeatureBounds (atomOwner ⟨6383,by decide⟩) (atomSpan ⟨6383,by decide⟩) (atomLeft ⟨6383,by decide⟩) (atomRight ⟨6383,by decide⟩) := by
  have hs : atomSpan ⟨6383,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6383,by decide⟩ = (⟨218719003,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6383,by decide⟩ = (⟨461367089,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6383_0_0j0
  · exact n6383_0_0j1
  · exact n6383_0_0j2
  · exact n6383_0_0j3
  · exact n6383_0_0j4
  · exact n6383_0_0j5
  · exact n6383_0_0j6
  · exact n6383_0_0j7
  · exact n6383_0_0j8
  · exact n6383_0_0j9
  · exact n6383_0_0j10
private theorem n6384_0_0j0 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6384_0_0v (by simp) n6384_0_0t0
private theorem n6384_0_0j1 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6384_0_0v (by simp) n6384_0_0t1
private theorem n6384_0_0j2 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6384_0_0v (by simp) n6384_0_0t2
private theorem n6384_0_0j3 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6384_0_0v (by simp) n6384_0_0t3
private theorem n6384_0_0j5 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6384_0_0v (by simp) n6384_0_0t5
private theorem n6384_0_0j6 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6384_0_0v (fun _ => activeSpan130) n6384_0_0t6
private theorem n6384_0_0j7 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6384_0_0v (by simp) n6384_0_0t7
private theorem n6384_0_0j8 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6384_0_0v (by simp) n6384_0_0t8
private theorem n6384_0_0j9 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6384_0_0v (by simp) n6384_0_0t9
private theorem n6384_0_0j4 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6384_valid endpointValue6385_valid endpointPass6384_4
private theorem n6384_0_0j10 : SpanFeatureComponent (atomOwner ⟨6384,by decide⟩) 130 (⟨461367089,707788800,by decide,by decide⟩ : ℚ) (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6384_valid endpointValue6385_valid endpointPass6384_10
theorem atomReplay6384 : Numerics.SpanFeatureBounds (atomOwner ⟨6384,by decide⟩) (atomSpan ⟨6384,by decide⟩) (atomLeft ⟨6384,by decide⟩) (atomRight ⟨6384,by decide⟩) := by
  have hs : atomSpan ⟨6384,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6384,by decide⟩ = (⟨461367089,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6384,by decide⟩ = (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6384_0_0j0
  · exact n6384_0_0j1
  · exact n6384_0_0j2
  · exact n6384_0_0j3
  · exact n6384_0_0j4
  · exact n6384_0_0j5
  · exact n6384_0_0j6
  · exact n6384_0_0j7
  · exact n6384_0_0j8
  · exact n6384_0_0j9
  · exact n6384_0_0j10
private theorem n6385_0_0j0 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6385_0_0v (by simp) n6385_0_0t0
private theorem n6385_0_0j1 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6385_0_0v (by simp) n6385_0_0t1
private theorem n6385_0_0j2 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6385_0_0v (by simp) n6385_0_0t2
private theorem n6385_0_0j3 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6385_0_0v (by simp) n6385_0_0t3
private theorem n6385_0_0j5 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6385_0_0v (by simp) n6385_0_0t5
private theorem n6385_0_0j6 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6385_0_0v (fun _ => activeSpan130) n6385_0_0t6
private theorem n6385_0_0j7 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6385_0_0v (by simp) n6385_0_0t7
private theorem n6385_0_0j8 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6385_0_0v (by simp) n6385_0_0t8
private theorem n6385_0_0j9 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6385_0_0v (by simp) n6385_0_0t9
private theorem n6385_0_0j4 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6385_valid endpointValue6386_valid endpointPass6385_4
private theorem n6385_0_0j10 : SpanFeatureComponent (atomOwner ⟨6385,by decide⟩) 130 (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) (⟨136705331,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6385_valid endpointValue6386_valid endpointPass6385_10
theorem atomReplay6385 : Numerics.SpanFeatureBounds (atomOwner ⟨6385,by decide⟩) (atomSpan ⟨6385,by decide⟩) (atomLeft ⟨6385,by decide⟩) (atomRight ⟨6385,by decide⟩) := by
  have hs : atomSpan ⟨6385,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6385,by decide⟩ = (⟨5905584479,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6385,by decide⟩ = (⟨136705331,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6385_0_0j0
  · exact n6385_0_0j1
  · exact n6385_0_0j2
  · exact n6385_0_0j3
  · exact n6385_0_0j4
  · exact n6385_0_0j5
  · exact n6385_0_0j6
  · exact n6385_0_0j7
  · exact n6385_0_0j8
  · exact n6385_0_0j9
  · exact n6385_0_0j10
private theorem n6386_0_0j0 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6386_0_0v (by simp) n6386_0_0t0
private theorem n6386_0_0j1 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6386_0_0v (by simp) n6386_0_0t1
private theorem n6386_0_0j2 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6386_0_0v (by simp) n6386_0_0t2
private theorem n6386_0_0j3 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6386_0_0v (by simp) n6386_0_0t3
private theorem n6386_0_0j5 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6386_0_0v (by simp) n6386_0_0t5
private theorem n6386_0_0j6 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6386_0_0v (fun _ => activeSpan130) n6386_0_0t6
private theorem n6386_0_0j7 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6386_0_0v (by simp) n6386_0_0t7
private theorem n6386_0_0j8 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6386_0_0v (by simp) n6386_0_0t8
private theorem n6386_0_0j9 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6386_0_0v (by simp) n6386_0_0t9
private theorem n6386_0_0j4 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6386_valid endpointValue6387_valid endpointPass6386_4
private theorem n6386_0_0j10 : SpanFeatureComponent (atomOwner ⟨6386,by decide⟩) 130 (⟨136705331,209715200,by decide,by decide⟩ : ℚ) (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6386_valid endpointValue6387_valid endpointPass6386_10
theorem atomReplay6386 : Numerics.SpanFeatureBounds (atomOwner ⟨6386,by decide⟩) (atomSpan ⟨6386,by decide⟩) (atomLeft ⟨6386,by decide⟩) (atomRight ⟨6386,by decide⟩) := by
  have hs : atomSpan ⟨6386,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6386,by decide⟩ = (⟨136705331,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6386,by decide⟩ = (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6386_0_0j0
  · exact n6386_0_0j1
  · exact n6386_0_0j2
  · exact n6386_0_0j3
  · exact n6386_0_0j4
  · exact n6386_0_0j5
  · exact n6386_0_0j6
  · exact n6386_0_0j7
  · exact n6386_0_0j8
  · exact n6386_0_0j9
  · exact n6386_0_0j10
private theorem n6387_0_0j0 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6387_0_0v (by simp) n6387_0_0t0
private theorem n6387_0_0j1 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6387_0_0v (by simp) n6387_0_0t1
private theorem n6387_0_0j2 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6387_0_0v (by simp) n6387_0_0t2
private theorem n6387_0_0j3 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6387_0_0v (by simp) n6387_0_0t3
private theorem n6387_0_0j5 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6387_0_0v (by simp) n6387_0_0t5
private theorem n6387_0_0j6 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6387_0_0v (fun _ => activeSpan130) n6387_0_0t6
private theorem n6387_0_0j7 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6387_0_0v (by simp) n6387_0_0t7
private theorem n6387_0_0j8 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6387_0_0v (by simp) n6387_0_0t8
private theorem n6387_0_0j9 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6387_0_0v (by simp) n6387_0_0t9
private theorem n6387_0_0j4 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6387_valid endpointValue6388_valid endpointPass6387_4
private theorem n6387_0_0j10 : SpanFeatureComponent (atomOwner ⟨6387,by decide⟩) 130 (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) (⟨22529,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6387_valid endpointValue6388_valid endpointPass6387_10
theorem atomReplay6387 : Numerics.SpanFeatureBounds (atomOwner ⟨6387,by decide⟩) (atomSpan ⟨6387,by decide⟩) (atomLeft ⟨6387,by decide⟩) (atomRight ⟨6387,by decide⟩) := by
  have hs : atomSpan ⟨6387,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6387,by decide⟩ = (⟨29528780993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6387,by decide⟩ = (⟨22529,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6387_0_0j0
  · exact n6387_0_0j1
  · exact n6387_0_0j2
  · exact n6387_0_0j3
  · exact n6387_0_0j4
  · exact n6387_0_0j5
  · exact n6387_0_0j6
  · exact n6387_0_0j7
  · exact n6387_0_0j8
  · exact n6387_0_0j9
  · exact n6387_0_0j10
private theorem n6388_0_0j0 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6388_0_0v (by simp) n6388_0_0t0
private theorem n6388_0_0j1 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6388_0_0v (by simp) n6388_0_0t1
private theorem n6388_0_0j2 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6388_0_0v (by simp) n6388_0_0t2
private theorem n6388_0_0j3 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6388_0_0v (by simp) n6388_0_0t3
private theorem n6388_0_0j5 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6388_0_0v (by simp) n6388_0_0t5
private theorem n6388_0_0j6 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6388_0_0v (fun _ => activeSpan130) n6388_0_0t6
private theorem n6388_0_0j7 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6388_0_0v (by simp) n6388_0_0t7
private theorem n6388_0_0j8 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6388_0_0v (by simp) n6388_0_0t8
private theorem n6388_0_0j9 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6388_0_0v (by simp) n6388_0_0t9
private theorem n6388_0_0j4 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6388_valid endpointValue6389_valid endpointPass6388_4
private theorem n6388_0_0j10 : SpanFeatureComponent (atomOwner ⟨6388,by decide⟩) 130 (⟨22529,34560,by decide,by decide⟩ : ℚ) (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6388_valid endpointValue6389_valid endpointPass6388_10
theorem atomReplay6388 : Numerics.SpanFeatureBounds (atomOwner ⟨6388,by decide⟩) (atomSpan ⟨6388,by decide⟩) (atomLeft ⟨6388,by decide⟩) (atomRight ⟨6388,by decide⟩) := by
  have hs : atomSpan ⟨6388,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6388,by decide⟩ = (⟨22529,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6388,by decide⟩ = (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6388_0_0j0
  · exact n6388_0_0j1
  · exact n6388_0_0j2
  · exact n6388_0_0j3
  · exact n6388_0_0j4
  · exact n6388_0_0j5
  · exact n6388_0_0j6
  · exact n6388_0_0j7
  · exact n6388_0_0j8
  · exact n6388_0_0j9
  · exact n6388_0_0j10
private theorem n6389_0_0j0 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6389_0_0v (by simp) n6389_0_0t0
private theorem n6389_0_0j1 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6389_0_0v (by simp) n6389_0_0t1
private theorem n6389_0_0j2 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6389_0_0v (by simp) n6389_0_0t2
private theorem n6389_0_0j3 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6389_0_0v (by simp) n6389_0_0t3
private theorem n6389_0_0j5 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6389_0_0v (by simp) n6389_0_0t5
private theorem n6389_0_0j6 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6389_0_0v (fun _ => activeSpan130) n6389_0_0t6
private theorem n6389_0_0j7 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6389_0_0v (by simp) n6389_0_0t7
private theorem n6389_0_0j8 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6389_0_0v (by simp) n6389_0_0t8
private theorem n6389_0_0j9 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6389_0_0v (by simp) n6389_0_0t9
private theorem n6389_0_0j4 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6389_valid endpointValue6390_valid endpointPass6389_4
private theorem n6389_0_0j10 : SpanFeatureComponent (atomOwner ⟨6389,by decide⟩) 130 (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) (⟨147650359,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6389_valid endpointValue6390_valid endpointPass6389_10
theorem atomReplay6389 : Numerics.SpanFeatureBounds (atomOwner ⟨6389,by decide⟩) (atomSpan ⟨6389,by decide⟩) (atomLeft ⟨6389,by decide⟩) (atomRight ⟨6389,by decide⟩) := by
  have hs : atomSpan ⟨6389,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6389,by decide⟩ = (⟨1093690413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6389,by decide⟩ = (⟨147650359,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6389_0_0j0
  · exact n6389_0_0j1
  · exact n6389_0_0j2
  · exact n6389_0_0j3
  · exact n6389_0_0j4
  · exact n6389_0_0j5
  · exact n6389_0_0j6
  · exact n6389_0_0j7
  · exact n6389_0_0j8
  · exact n6389_0_0j9
  · exact n6389_0_0j10
private theorem n6390_0_0j0 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6390_0_0v (by simp) n6390_0_0t0
private theorem n6390_0_0j1 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6390_0_0v (by simp) n6390_0_0t1
private theorem n6390_0_0j2 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6390_0_0v (by simp) n6390_0_0t2
private theorem n6390_0_0j3 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6390_0_0v (by simp) n6390_0_0t3
private theorem n6390_0_0j5 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6390_0_0v (by simp) n6390_0_0t5
private theorem n6390_0_0j6 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6390_0_0v (fun _ => activeSpan130) n6390_0_0t6
private theorem n6390_0_0j7 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6390_0_0v (by simp) n6390_0_0t7
private theorem n6390_0_0j8 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6390_0_0v (by simp) n6390_0_0t8
private theorem n6390_0_0j9 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6390_0_0v (by simp) n6390_0_0t9
private theorem n6390_0_0j4 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6390_valid endpointValue6391_valid endpointPass6390_4
private theorem n6390_0_0j10 : SpanFeatureComponent (atomOwner ⟨6390,by decide⟩) 130 (⟨147650359,226492416,by decide,by decide⟩ : ℚ) (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6390_valid endpointValue6391_valid endpointPass6390_10
theorem atomReplay6390 : Numerics.SpanFeatureBounds (atomOwner ⟨6390,by decide⟩) (atomSpan ⟨6390,by decide⟩) (atomLeft ⟨6390,by decide⟩) (atomRight ⟨6390,by decide⟩) := by
  have hs : atomSpan ⟨6390,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6390,by decide⟩ = (⟨147650359,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6390,by decide⟩ = (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6390_0_0j0
  · exact n6390_0_0j1
  · exact n6390_0_0j2
  · exact n6390_0_0j3
  · exact n6390_0_0j4
  · exact n6390_0_0j5
  · exact n6390_0_0j6
  · exact n6390_0_0j7
  · exact n6390_0_0j8
  · exact n6390_0_0j9
  · exact n6390_0_0j10
private theorem n6391_0_0j0 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6391_0_0v (by simp) n6391_0_0t0
private theorem n6391_0_0j1 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6391_0_0v (by simp) n6391_0_0t1
private theorem n6391_0_0j2 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6391_0_0v (by simp) n6391_0_0t2
private theorem n6391_0_0j3 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6391_0_0v (by simp) n6391_0_0t3
private theorem n6391_0_0j5 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6391_0_0v (by simp) n6391_0_0t5
private theorem n6391_0_0j6 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6391_0_0v (fun _ => activeSpan130) n6391_0_0t6
private theorem n6391_0_0j7 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6391_0_0v (by simp) n6391_0_0t7
private theorem n6391_0_0j8 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6391_0_0v (by simp) n6391_0_0t8
private theorem n6391_0_0j9 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6391_0_0v (by simp) n6391_0_0t9
private theorem n6391_0_0j4 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6391_valid endpointValue6392_valid endpointPass6391_4
private theorem n6391_0_0j10 : SpanFeatureComponent (atomOwner ⟨6391,by decide⟩) 130 (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) (⟨17089661,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6391_valid endpointValue6392_valid endpointPass6391_10
theorem atomReplay6391 : Numerics.SpanFeatureBounds (atomOwner ⟨6391,by decide⟩) (atomSpan ⟨6391,by decide⟩) (atomLeft ⟨6391,by decide⟩) (atomRight ⟨6391,by decide⟩) := by
  have hs : atomSpan ⟨6391,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6391,by decide⟩ = (⟨29530502821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6391,by decide⟩ = (⟨17089661,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6391_0_0j0
  · exact n6391_0_0j1
  · exact n6391_0_0j2
  · exact n6391_0_0j3
  · exact n6391_0_0j4
  · exact n6391_0_0j5
  · exact n6391_0_0j6
  · exact n6391_0_0j7
  · exact n6391_0_0j8
  · exact n6391_0_0j9
  · exact n6391_0_0j10
private theorem n6392_0_0j0 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6392_0_0v (by simp) n6392_0_0t0
private theorem n6392_0_0j1 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6392_0_0v (by simp) n6392_0_0t1
private theorem n6392_0_0j2 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6392_0_0v (by simp) n6392_0_0t2
private theorem n6392_0_0j3 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6392_0_0v (by simp) n6392_0_0t3
private theorem n6392_0_0j5 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6392_0_0v (by simp) n6392_0_0t5
private theorem n6392_0_0j6 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6392_0_0v (fun _ => activeSpan130) n6392_0_0t6
private theorem n6392_0_0j7 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6392_0_0v (by simp) n6392_0_0t7
private theorem n6392_0_0j8 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6392_0_0v (by simp) n6392_0_0t8
private theorem n6392_0_0j9 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6392_0_0v (by simp) n6392_0_0t9
private theorem n6392_0_0j4 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6392_valid endpointValue6393_valid endpointPass6392_4
private theorem n6392_0_0j10 : SpanFeatureComponent (atomOwner ⟨6392,by decide⟩) 130 (⟨17089661,26214400,by decide,by decide⟩ : ℚ) (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6392_valid endpointValue6393_valid endpointPass6392_10
theorem atomReplay6392 : Numerics.SpanFeatureBounds (atomOwner ⟨6392,by decide⟩) (atomSpan ⟨6392,by decide⟩) (atomLeft ⟨6392,by decide⟩) (atomRight ⟨6392,by decide⟩) := by
  have hs : atomSpan ⟨6392,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6392,by decide⟩ = (⟨17089661,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6392,by decide⟩ = (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6392_0_0j0
  · exact n6392_0_0j1
  · exact n6392_0_0j2
  · exact n6392_0_0j3
  · exact n6392_0_0j4
  · exact n6392_0_0j5
  · exact n6392_0_0j6
  · exact n6392_0_0j7
  · exact n6392_0_0j8
  · exact n6392_0_0j9
  · exact n6392_0_0j10
private theorem n6393_0_0j0 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6393_0_0v (by simp) n6393_0_0t0
private theorem n6393_0_0j1 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6393_0_0v (by simp) n6393_0_0t1
private theorem n6393_0_0j2 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6393_0_0v (by simp) n6393_0_0t2
private theorem n6393_0_0j3 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6393_0_0v (by simp) n6393_0_0t3
private theorem n6393_0_0j5 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6393_0_0v (by simp) n6393_0_0t5
private theorem n6393_0_0j6 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6393_0_0v (fun _ => activeSpan130) n6393_0_0t6
private theorem n6393_0_0j7 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6393_0_0v (by simp) n6393_0_0t7
private theorem n6393_0_0j8 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6393_0_0v (by simp) n6393_0_0t8
private theorem n6393_0_0j9 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6393_0_0v (by simp) n6393_0_0t9
private theorem n6393_0_0j4 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6393_valid endpointValue6394_valid endpointPass6393_4
private theorem n6393_0_0j10 : SpanFeatureComponent (atomOwner ⟨6393,by decide⟩) 130 (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6393_valid endpointValue6394_valid endpointPass6393_10
theorem atomReplay6393 : Numerics.SpanFeatureBounds (atomOwner ⟨6393,by decide⟩) (atomSpan ⟨6393,by decide⟩) (atomLeft ⟨6393,by decide⟩) (atomRight ⟨6393,by decide⟩) := by
  have hs : atomSpan ⟨6393,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6393,by decide⟩ = (⟨5906273191,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6393,by decide⟩ = (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6393_0_0j0
  · exact n6393_0_0j1
  · exact n6393_0_0j2
  · exact n6393_0_0j3
  · exact n6393_0_0j4
  · exact n6393_0_0j5
  · exact n6393_0_0j6
  · exact n6393_0_0j7
  · exact n6393_0_0j8
  · exact n6393_0_0j9
  · exact n6393_0_0j10
private theorem n6394_0_0j0 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6394_0_0v (by simp) n6394_0_0t0
private theorem n6394_0_0j1 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6394_0_0v (by simp) n6394_0_0t1
private theorem n6394_0_0j2 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6394_0_0v (by simp) n6394_0_0t2
private theorem n6394_0_0j3 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6394_0_0v (by simp) n6394_0_0t3
private theorem n6394_0_0j5 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6394_0_0v (by simp) n6394_0_0t5
private theorem n6394_0_0j6 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6394_0_0v (fun _ => activeSpan130) n6394_0_0t6
private theorem n6394_0_0j7 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6394_0_0v (by simp) n6394_0_0t7
private theorem n6394_0_0j8 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6394_0_0v (by simp) n6394_0_0t8
private theorem n6394_0_0j9 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6394_0_0v (by simp) n6394_0_0t9
private theorem n6394_0_0j4 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6394_valid endpointValue6395_valid endpointPass6394_4
private theorem n6394_0_0j10 : SpanFeatureComponent (atomOwner ⟨6394,by decide⟩) 130 (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) (⟨218757263,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6394_valid endpointValue6395_valid endpointPass6394_10
theorem atomReplay6394 : Numerics.SpanFeatureBounds (atomOwner ⟨6394,by decide⟩) (atomSpan ⟨6394,by decide⟩) (atomLeft ⟨6394,by decide⟩) (atomRight ⟨6394,by decide⟩) := by
  have hs : atomSpan ⟨6394,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6394,by decide⟩ = (⟨3691474757,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6394,by decide⟩ = (⟨218757263,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6394_0_0j0
  · exact n6394_0_0j1
  · exact n6394_0_0j2
  · exact n6394_0_0j3
  · exact n6394_0_0j4
  · exact n6394_0_0j5
  · exact n6394_0_0j6
  · exact n6394_0_0j7
  · exact n6394_0_0j8
  · exact n6394_0_0j9
  · exact n6394_0_0j10
private theorem n6395_0_0j0 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6395_0_0v (by simp) n6395_0_0t0
private theorem n6395_0_0j1 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6395_0_0v (by simp) n6395_0_0t1
private theorem n6395_0_0j2 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6395_0_0v (by simp) n6395_0_0t2
private theorem n6395_0_0j3 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6395_0_0v (by simp) n6395_0_0t3
private theorem n6395_0_0j5 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6395_0_0v (by simp) n6395_0_0t5
private theorem n6395_0_0j6 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6395_0_0v (fun _ => activeSpan130) n6395_0_0t6
private theorem n6395_0_0j7 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6395_0_0v (by simp) n6395_0_0t7
private theorem n6395_0_0j8 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6395_0_0v (by simp) n6395_0_0t8
private theorem n6395_0_0j9 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6395_0_0v (by simp) n6395_0_0t9
private theorem n6395_0_0j4 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6395_valid endpointValue6396_valid endpointPass6395_4
private theorem n6395_0_0j10 : SpanFeatureComponent (atomOwner ⟨6395,by decide⟩) 130 (⟨218757263,335544320,by decide,by decide⟩ : ℚ) (⟨57680983,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6395_valid endpointValue6396_valid endpointPass6395_10
theorem atomReplay6395 : Numerics.SpanFeatureBounds (atomOwner ⟨6395,by decide⟩) (atomSpan ⟨6395,by decide⟩) (atomLeft ⟨6395,by decide⟩) (atomRight ⟨6395,by decide⟩) := by
  have hs : atomSpan ⟨6395,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6395,by decide⟩ = (⟨218757263,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6395,by decide⟩ = (⟨57680983,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6395_0_0j0
  · exact n6395_0_0j1
  · exact n6395_0_0j2
  · exact n6395_0_0j3
  · exact n6395_0_0j4
  · exact n6395_0_0j5
  · exact n6395_0_0j6
  · exact n6395_0_0j7
  · exact n6395_0_0j8
  · exact n6395_0_0j9
  · exact n6395_0_0j10
private theorem n6396_0_0j0 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6396_0_0v (by simp) n6396_0_0t0
private theorem n6396_0_0j1 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6396_0_0v (by simp) n6396_0_0t1
private theorem n6396_0_0j2 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6396_0_0v (by simp) n6396_0_0t2
private theorem n6396_0_0j3 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6396_0_0v (by simp) n6396_0_0t3
private theorem n6396_0_0j5 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6396_0_0v (by simp) n6396_0_0t5
private theorem n6396_0_0j6 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6396_0_0v (fun _ => activeSpan130) n6396_0_0t6
private theorem n6396_0_0j7 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6396_0_0v (by simp) n6396_0_0t7
private theorem n6396_0_0j8 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6396_0_0v (by simp) n6396_0_0t8
private theorem n6396_0_0j9 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6396_0_0v (by simp) n6396_0_0t9
private theorem n6396_0_0j4 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6396_valid endpointValue6397_valid endpointPass6396_4
private theorem n6396_0_0j10 : SpanFeatureComponent (atomOwner ⟨6396,by decide⟩) 130 (⟨57680983,88473600,by decide,by decide⟩ : ℚ) (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6396_valid endpointValue6397_valid endpointPass6396_10
theorem atomReplay6396 : Numerics.SpanFeatureBounds (atomOwner ⟨6396,by decide⟩) (atomSpan ⟨6396,by decide⟩) (atomLeft ⟨6396,by decide⟩) (atomRight ⟨6396,by decide⟩) := by
  have hs : atomSpan ⟨6396,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6396,by decide⟩ = (⟨57680983,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6396,by decide⟩ = (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6396_0_0j0
  · exact n6396_0_0j1
  · exact n6396_0_0j2
  · exact n6396_0_0j3
  · exact n6396_0_0j4
  · exact n6396_0_0j5
  · exact n6396_0_0j6
  · exact n6396_0_0j7
  · exact n6396_0_0j8
  · exact n6396_0_0j9
  · exact n6396_0_0j10
private theorem n6397_0_0j0 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6397_0_0v (by simp) n6397_0_0t0
private theorem n6397_0_0j1 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6397_0_0v (by simp) n6397_0_0t1
private theorem n6397_0_0j2 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6397_0_0v (by simp) n6397_0_0t2
private theorem n6397_0_0j3 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6397_0_0v (by simp) n6397_0_0t3
private theorem n6397_0_0j5 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6397_0_0v (by simp) n6397_0_0t5
private theorem n6397_0_0j6 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6397_0_0v (fun _ => activeSpan130) n6397_0_0t6
private theorem n6397_0_0j7 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6397_0_0v (by simp) n6397_0_0t7
private theorem n6397_0_0j8 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6397_0_0v (by simp) n6397_0_0t8
private theorem n6397_0_0j9 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6397_0_0v (by simp) n6397_0_0t9
private theorem n6397_0_0j4 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6397_valid endpointValue6398_valid endpointPass6397_4
private theorem n6397_0_0j10 : SpanFeatureComponent (atomOwner ⟨6397,by decide⟩) 130 (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) (⟨27345861,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6397_valid endpointValue6398_valid endpointPass6397_10
theorem atomReplay6397 : Numerics.SpanFeatureBounds (atomOwner ⟨6397,by decide⟩) (atomSpan ⟨6397,by decide⟩) (atomLeft ⟨6397,by decide⟩) (atomRight ⟨6397,by decide⟩) := by
  have hs : atomSpan ⟨6397,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6397,by decide⟩ = (⟨29533096423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6397,by decide⟩ = (⟨27345861,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6397_0_0j0
  · exact n6397_0_0j1
  · exact n6397_0_0j2
  · exact n6397_0_0j3
  · exact n6397_0_0j4
  · exact n6397_0_0j5
  · exact n6397_0_0j6
  · exact n6397_0_0j7
  · exact n6397_0_0j8
  · exact n6397_0_0j9
  · exact n6397_0_0j10
private theorem n6398_0_0j0 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6398_0_0v (by simp) n6398_0_0t0
private theorem n6398_0_0j1 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6398_0_0v (by simp) n6398_0_0t1
private theorem n6398_0_0j2 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6398_0_0v (by simp) n6398_0_0t2
private theorem n6398_0_0j3 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6398_0_0v (by simp) n6398_0_0t3
private theorem n6398_0_0j5 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6398_0_0v (by simp) n6398_0_0t5
private theorem n6398_0_0j6 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6398_0_0v (fun _ => activeSpan130) n6398_0_0t6
private theorem n6398_0_0j7 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6398_0_0v (by simp) n6398_0_0t7
private theorem n6398_0_0j8 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6398_0_0v (by simp) n6398_0_0t8
private theorem n6398_0_0j9 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6398_0_0v (by simp) n6398_0_0t9
private theorem n6398_0_0j4 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6398_valid endpointValue6399_valid endpointPass6398_4
private theorem n6398_0_0j10 : SpanFeatureComponent (atomOwner ⟨6398,by decide⟩) 130 (⟨27345861,41943040,by decide,by decide⟩ : ℚ) (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6398_valid endpointValue6399_valid endpointPass6398_10
theorem atomReplay6398 : Numerics.SpanFeatureBounds (atomOwner ⟨6398,by decide⟩) (atomSpan ⟨6398,by decide⟩) (atomLeft ⟨6398,by decide⟩) (atomRight ⟨6398,by decide⟩) := by
  have hs : atomSpan ⟨6398,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6398,by decide⟩ = (⟨27345861,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6398,by decide⟩ = (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6398_0_0j0
  · exact n6398_0_0j1
  · exact n6398_0_0j2
  · exact n6398_0_0j3
  · exact n6398_0_0j4
  · exact n6398_0_0j5
  · exact n6398_0_0j6
  · exact n6398_0_0j7
  · exact n6398_0_0j8
  · exact n6398_0_0j9
  · exact n6398_0_0j10
private theorem n6399_0_0j0 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6399_0_0v (by simp) n6399_0_0t0
private theorem n6399_0_0j1 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6399_0_0v (by simp) n6399_0_0t1
private theorem n6399_0_0j2 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6399_0_0v (by simp) n6399_0_0t2
private theorem n6399_0_0j3 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6399_0_0v (by simp) n6399_0_0t3
private theorem n6399_0_0j5 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6399_0_0v (by simp) n6399_0_0t5
private theorem n6399_0_0j6 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes130) n6399_0_0v (fun _ => activeSpan130) n6399_0_0t6
private theorem n6399_0_0j7 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6399_0_0v (by simp) n6399_0_0t7
private theorem n6399_0_0j8 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6399_0_0v (by simp) n6399_0_0t8
private theorem n6399_0_0j9 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6399_0_0v (by simp) n6399_0_0t9
private theorem n6399_0_0j4 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion137.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6399_valid endpointValue6400_valid endpointPass6399_4
private theorem n6399_0_0j10 : SpanFeatureComponent (atomOwner ⟨6399,by decide⟩) 130 (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) (⟨92294993,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion385.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6399_valid endpointValue6400_valid endpointPass6399_10
theorem atomReplay6399 : Numerics.SpanFeatureBounds (atomOwner ⟨6399,by decide⟩) (atomSpan ⟨6399,by decide⟩) (atomLeft ⟨6399,by decide⟩) (atomRight ⟨6399,by decide⟩) := by
  have hs : atomSpan ⟨6399,by decide⟩ = 130 := by decide +kernel
  have hl : atomLeft ⟨6399,by decide⟩ = (⟨29533963661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6399,by decide⟩ = (⟨92294993,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6399_0_0j0
  · exact n6399_0_0j1
  · exact n6399_0_0j2
  · exact n6399_0_0j3
  · exact n6399_0_0j4
  · exact n6399_0_0j5
  · exact n6399_0_0j6
  · exact n6399_0_0j7
  · exact n6399_0_0j8
  · exact n6399_0_0j9
  · exact n6399_0_0j10

theorem replayPart199 : CoversIndices AtomReplayed 6368 6400 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6368 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6368
  · intro h
    exact atomReplay6369
  · intro h
    exact atomReplay6370
  · intro h
    exact atomReplay6371
  · intro h
    exact atomReplay6372
  · intro h
    exact atomReplay6373
  · intro h
    exact atomReplay6374
  · intro h
    exact atomReplay6375
  · intro h
    exact atomReplay6376
  · intro h
    exact atomReplay6377
  · intro h
    exact atomReplay6378
  · intro h
    exact atomReplay6379
  · intro h
    exact atomReplay6380
  · intro h
    exact atomReplay6381
  · intro h
    exact atomReplay6382
  · intro h
    exact atomReplay6383
  · intro h
    exact atomReplay6384
  · intro h
    exact atomReplay6385
  · intro h
    exact atomReplay6386
  · intro h
    exact atomReplay6387
  · intro h
    exact atomReplay6388
  · intro h
    exact atomReplay6389
  · intro h
    exact atomReplay6390
  · intro h
    exact atomReplay6391
  · intro h
    exact atomReplay6392
  · intro h
    exact atomReplay6393
  · intro h
    exact atomReplay6394
  · intro h
    exact atomReplay6395
  · intro h
    exact atomReplay6396
  · intro h
    exact atomReplay6397
  · intro h
    exact atomReplay6398
  · intro h
    exact atomReplay6399
end Frankl.CertificateFeature
