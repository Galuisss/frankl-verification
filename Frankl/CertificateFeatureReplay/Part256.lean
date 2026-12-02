import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part256
import Frankl.CertificateFeatureReplay.Part254
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8192_0_0j0 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8192_0_0v (by simp) n8192_0_0t0
private theorem n8192_0_0j1 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8192_0_0v (by simp) n8192_0_0t1
private theorem n8192_0_0j2 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8192_0_0v (by simp) n8192_0_0t2
private theorem n8192_0_0j3 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8192_0_0v (by simp) n8192_0_0t3
private theorem n8192_0_0j5 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8192_0_0v (by simp) n8192_0_0t5
private theorem n8192_0_0j6 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8192_0_0v (fun _ => activeSpan133) n8192_0_0t6
private theorem n8192_0_0j7 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8192_0_0v (by simp) n8192_0_0t7
private theorem n8192_0_0j8 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8192_0_0v (by simp) n8192_0_0t8
private theorem n8192_0_0j9 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8192_0_0v (by simp) n8192_0_0t9
private theorem n8192_0_0j4 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8192_valid endpointValue8193_valid endpointPass8192_4
private theorem n8192_0_0j10 : SpanFeatureComponent (atomOwner ⟨8192,by decide⟩) 133 (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8192_valid endpointValue8193_valid endpointPass8192_10
theorem atomReplay8192 : Numerics.SpanFeatureBounds (atomOwner ⟨8192,by decide⟩) (atomSpan ⟨8192,by decide⟩) (atomLeft ⟨8192,by decide⟩) (atomRight ⟨8192,by decide⟩) := by
  have hs : atomSpan ⟨8192,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8192,by decide⟩ = (⟨30210843203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8192,by decide⟩ = (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8192_0_0j0
  · exact n8192_0_0j1
  · exact n8192_0_0j2
  · exact n8192_0_0j3
  · exact n8192_0_0j4
  · exact n8192_0_0j5
  · exact n8192_0_0j6
  · exact n8192_0_0j7
  · exact n8192_0_0j8
  · exact n8192_0_0j9
  · exact n8192_0_0j10
private theorem n8193_0_0j0 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8193_0_0v (by simp) n8193_0_0t0
private theorem n8193_0_0j1 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8193_0_0v (by simp) n8193_0_0t1
private theorem n8193_0_0j2 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8193_0_0v (by simp) n8193_0_0t2
private theorem n8193_0_0j3 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8193_0_0v (by simp) n8193_0_0t3
private theorem n8193_0_0j5 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8193_0_0v (by simp) n8193_0_0t5
private theorem n8193_0_0j6 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8193_0_0v (fun _ => activeSpan133) n8193_0_0t6
private theorem n8193_0_0j7 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8193_0_0v (by simp) n8193_0_0t7
private theorem n8193_0_0j8 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8193_0_0v (by simp) n8193_0_0t8
private theorem n8193_0_0j9 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8193_0_0v (by simp) n8193_0_0t9
private theorem n8193_0_0j4 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8193_valid endpointValue8194_valid endpointPass8193_4
private theorem n8193_0_0j10 : SpanFeatureComponent (atomOwner ⟨8193,by decide⟩) 133 (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8193_valid endpointValue8194_valid endpointPass8193_10
theorem atomReplay8193 : Numerics.SpanFeatureBounds (atomOwner ⟨8193,by decide⟩) (atomSpan ⟨8193,by decide⟩) (atomLeft ⟨8193,by decide⟩) (atomRight ⟨8193,by decide⟩) := by
  have hs : atomSpan ⟨8193,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8193,by decide⟩ = (⟨3776409413,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8193,by decide⟩ = (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8193_0_0j0
  · exact n8193_0_0j1
  · exact n8193_0_0j2
  · exact n8193_0_0j3
  · exact n8193_0_0j4
  · exact n8193_0_0j5
  · exact n8193_0_0j6
  · exact n8193_0_0j7
  · exact n8193_0_0j8
  · exact n8193_0_0j9
  · exact n8193_0_0j10
private theorem n8194_0_0j0 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8194_0_0v (by simp) n8194_0_0t0
private theorem n8194_0_0j1 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8194_0_0v (by simp) n8194_0_0t1
private theorem n8194_0_0j2 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8194_0_0v (by simp) n8194_0_0t2
private theorem n8194_0_0j3 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8194_0_0v (by simp) n8194_0_0t3
private theorem n8194_0_0j5 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8194_0_0v (by simp) n8194_0_0t5
private theorem n8194_0_0j6 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8194_0_0v (fun _ => activeSpan133) n8194_0_0t6
private theorem n8194_0_0j7 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8194_0_0v (by simp) n8194_0_0t7
private theorem n8194_0_0j8 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8194_0_0v (by simp) n8194_0_0t8
private theorem n8194_0_0j9 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8194_0_0v (by simp) n8194_0_0t9
private theorem n8194_0_0j4 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8194_valid endpointValue8195_valid endpointPass8194_4
private theorem n8194_0_0j10 : SpanFeatureComponent (atomOwner ⟨8194,by decide⟩) 133 (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) (⟨59008087,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8194_valid endpointValue8195_valid endpointPass8194_10
theorem atomReplay8194 : Numerics.SpanFeatureBounds (atomOwner ⟨8194,by decide⟩) (atomSpan ⟨8194,by decide⟩) (atomLeft ⟨8194,by decide⟩) (atomRight ⟨8194,by decide⟩) := by
  have hs : atomSpan ⟨8194,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8194,by decide⟩ = (⟨1118952139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8194,by decide⟩ = (⟨59008087,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8194_0_0j0
  · exact n8194_0_0j1
  · exact n8194_0_0j2
  · exact n8194_0_0j3
  · exact n8194_0_0j4
  · exact n8194_0_0j5
  · exact n8194_0_0j6
  · exact n8194_0_0j7
  · exact n8194_0_0j8
  · exact n8194_0_0j9
  · exact n8194_0_0j10
private theorem n8195_0_0j0 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8195_0_0v (by simp) n8195_0_0t0
private theorem n8195_0_0j1 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8195_0_0v (by simp) n8195_0_0t1
private theorem n8195_0_0j2 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8195_0_0v (by simp) n8195_0_0t2
private theorem n8195_0_0j3 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8195_0_0v (by simp) n8195_0_0t3
private theorem n8195_0_0j5 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8195_0_0v (by simp) n8195_0_0t5
private theorem n8195_0_0j6 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8195_0_0v (fun _ => activeSpan133) n8195_0_0t6
private theorem n8195_0_0j7 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8195_0_0v (by simp) n8195_0_0t7
private theorem n8195_0_0j8 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8195_0_0v (by simp) n8195_0_0t8
private theorem n8195_0_0j9 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8195_0_0v (by simp) n8195_0_0t9
private theorem n8195_0_0j4 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8195_valid endpointValue8196_valid endpointPass8195_4
private theorem n8195_0_0j10 : SpanFeatureComponent (atomOwner ⟨8195,by decide⟩) 133 (⟨59008087,88473600,by decide,by decide⟩ : ℚ) (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8195_valid endpointValue8196_valid endpointPass8195_10
theorem atomReplay8195 : Numerics.SpanFeatureBounds (atomOwner ⟨8195,by decide⟩) (atomSpan ⟨8195,by decide⟩) (atomLeft ⟨8195,by decide⟩) (atomRight ⟨8195,by decide⟩) := by
  have hs : atomSpan ⟨8195,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8195,by decide⟩ = (⟨59008087,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8195,by decide⟩ = (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8195_0_0j0
  · exact n8195_0_0j1
  · exact n8195_0_0j2
  · exact n8195_0_0j3
  · exact n8195_0_0j4
  · exact n8195_0_0j5
  · exact n8195_0_0j6
  · exact n8195_0_0j7
  · exact n8195_0_0j8
  · exact n8195_0_0j9
  · exact n8195_0_0j10
private theorem n8196_0_0j0 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8196_0_0v (by simp) n8196_0_0t0
private theorem n8196_0_0j1 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8196_0_0v (by simp) n8196_0_0t1
private theorem n8196_0_0j2 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8196_0_0v (by simp) n8196_0_0t2
private theorem n8196_0_0j3 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8196_0_0v (by simp) n8196_0_0t3
private theorem n8196_0_0j5 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8196_0_0v (by simp) n8196_0_0t5
private theorem n8196_0_0j6 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8196_0_0v (fun _ => activeSpan133) n8196_0_0t6
private theorem n8196_0_0j7 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8196_0_0v (by simp) n8196_0_0t7
private theorem n8196_0_0j8 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8196_0_0v (by simp) n8196_0_0t8
private theorem n8196_0_0j9 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8196_0_0v (by simp) n8196_0_0t9
private theorem n8196_0_0j4 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8196_valid endpointValue8197_valid endpointPass8196_4
private theorem n8196_0_0j10 : SpanFeatureComponent (atomOwner ⟨8196,by decide⟩) 133 (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) (⟨139875033,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8196_valid endpointValue8197_valid endpointPass8196_10
theorem atomReplay8196 : Numerics.SpanFeatureBounds (atomOwner ⟨8196,by decide⟩) (atomSpan ⟨8196,by decide⟩) (atomLeft ⟨8196,by decide⟩) (atomRight ⟨8196,by decide⟩) := by
  have hs : atomSpan ⟨8196,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8196,by decide⟩ = (⟨30212573671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8196,by decide⟩ = (⟨139875033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8196_0_0j0
  · exact n8196_0_0j1
  · exact n8196_0_0j2
  · exact n8196_0_0j3
  · exact n8196_0_0j4
  · exact n8196_0_0j5
  · exact n8196_0_0j6
  · exact n8196_0_0j7
  · exact n8196_0_0j8
  · exact n8196_0_0j9
  · exact n8196_0_0j10
private theorem n8197_0_0j0 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8197_0_0v (by simp) n8197_0_0t0
private theorem n8197_0_0j1 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8197_0_0v (by simp) n8197_0_0t1
private theorem n8197_0_0j2 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8197_0_0v (by simp) n8197_0_0t2
private theorem n8197_0_0j3 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8197_0_0v (by simp) n8197_0_0t3
private theorem n8197_0_0j5 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8197_0_0v (by simp) n8197_0_0t5
private theorem n8197_0_0j6 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8197_0_0v (fun _ => activeSpan133) n8197_0_0t6
private theorem n8197_0_0j7 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8197_0_0v (by simp) n8197_0_0t7
private theorem n8197_0_0j8 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8197_0_0v (by simp) n8197_0_0t8
private theorem n8197_0_0j9 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8197_0_0v (by simp) n8197_0_0t9
private theorem n8197_0_0j4 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8197_valid endpointValue8198_valid endpointPass8197_4
private theorem n8197_0_0j10 : SpanFeatureComponent (atomOwner ⟨8197,by decide⟩) 133 (⟨139875033,209715200,by decide,by decide⟩ : ℚ) (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8197_valid endpointValue8198_valid endpointPass8197_10
theorem atomReplay8197 : Numerics.SpanFeatureBounds (atomOwner ⟨8197,by decide⟩) (atomSpan ⟨8197,by decide⟩) (atomLeft ⟨8197,by decide⟩) (atomRight ⟨8197,by decide⟩) := by
  have hs : atomSpan ⟨8197,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8197,by decide⟩ = (⟨139875033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8197,by decide⟩ = (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8197_0_0j0
  · exact n8197_0_0j1
  · exact n8197_0_0j2
  · exact n8197_0_0j3
  · exact n8197_0_0j4
  · exact n8197_0_0j5
  · exact n8197_0_0j6
  · exact n8197_0_0j7
  · exact n8197_0_0j8
  · exact n8197_0_0j9
  · exact n8197_0_0j10
private theorem n8198_0_0j0 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8198_0_0v (by simp) n8198_0_0t0
private theorem n8198_0_0j1 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8198_0_0v (by simp) n8198_0_0t1
private theorem n8198_0_0j2 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8198_0_0v (by simp) n8198_0_0t2
private theorem n8198_0_0j3 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8198_0_0v (by simp) n8198_0_0t3
private theorem n8198_0_0j5 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8198_0_0v (by simp) n8198_0_0t5
private theorem n8198_0_0j6 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8198_0_0v (fun _ => activeSpan133) n8198_0_0t6
private theorem n8198_0_0j7 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8198_0_0v (by simp) n8198_0_0t7
private theorem n8198_0_0j8 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8198_0_0v (by simp) n8198_0_0t8
private theorem n8198_0_0j9 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8198_0_0v (by simp) n8198_0_0t9
private theorem n8198_0_0j4 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8198_valid endpointValue8199_valid endpointPass8198_4
private theorem n8198_0_0j10 : SpanFeatureComponent (atomOwner ⟨8198,by decide⟩) 133 (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) (⟨472091797,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8198_valid endpointValue8199_valid endpointPass8198_10
theorem atomReplay8198 : Numerics.SpanFeatureBounds (atomOwner ⟨8198,by decide⟩) (atomSpan ⟨8198,by decide⟩) (atomLeft ⟨8198,by decide⟩) (atomRight ⟨8198,by decide⟩) := by
  have hs : atomSpan ⟨8198,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8198,by decide⟩ = (⟨30213440909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8198,by decide⟩ = (⟨472091797,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8198_0_0j0
  · exact n8198_0_0j1
  · exact n8198_0_0j2
  · exact n8198_0_0j3
  · exact n8198_0_0j4
  · exact n8198_0_0j5
  · exact n8198_0_0j6
  · exact n8198_0_0j7
  · exact n8198_0_0j8
  · exact n8198_0_0j9
  · exact n8198_0_0j10
private theorem n8199_0_0j0 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8199_0_0v (by simp) n8199_0_0t0
private theorem n8199_0_0j1 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8199_0_0v (by simp) n8199_0_0t1
private theorem n8199_0_0j2 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8199_0_0v (by simp) n8199_0_0t2
private theorem n8199_0_0j3 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8199_0_0v (by simp) n8199_0_0t3
private theorem n8199_0_0j5 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8199_0_0v (by simp) n8199_0_0t5
private theorem n8199_0_0j6 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8199_0_0v (fun _ => activeSpan133) n8199_0_0t6
private theorem n8199_0_0j7 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8199_0_0v (by simp) n8199_0_0t7
private theorem n8199_0_0j8 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8199_0_0v (by simp) n8199_0_0t8
private theorem n8199_0_0j9 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8199_0_0v (by simp) n8199_0_0t9
private theorem n8199_0_0j4 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8199_valid endpointValue8200_valid endpointPass8199_4
private theorem n8199_0_0j10 : SpanFeatureComponent (atomOwner ⟨8199,by decide⟩) 133 (⟨472091797,707788800,by decide,by decide⟩ : ℚ) (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8199_valid endpointValue8200_valid endpointPass8199_10
theorem atomReplay8199 : Numerics.SpanFeatureBounds (atomOwner ⟨8199,by decide⟩) (atomSpan ⟨8199,by decide⟩) (atomLeft ⟨8199,by decide⟩) (atomRight ⟨8199,by decide⟩) := by
  have hs : atomSpan ⟨8199,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8199,by decide⟩ = (⟨472091797,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8199,by decide⟩ = (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8199_0_0j0
  · exact n8199_0_0j1
  · exact n8199_0_0j2
  · exact n8199_0_0j3
  · exact n8199_0_0j4
  · exact n8199_0_0j5
  · exact n8199_0_0j6
  · exact n8199_0_0j7
  · exact n8199_0_0j8
  · exact n8199_0_0j9
  · exact n8199_0_0j10
private theorem n8200_0_0j0 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8200_0_0v (by simp) n8200_0_0t0
private theorem n8200_0_0j1 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8200_0_0v (by simp) n8200_0_0t1
private theorem n8200_0_0j2 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8200_0_0v (by simp) n8200_0_0t2
private theorem n8200_0_0j3 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8200_0_0v (by simp) n8200_0_0t3
private theorem n8200_0_0j5 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8200_0_0v (by simp) n8200_0_0t5
private theorem n8200_0_0j6 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8200_0_0v (fun _ => activeSpan133) n8200_0_0t6
private theorem n8200_0_0j7 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8200_0_0v (by simp) n8200_0_0t7
private theorem n8200_0_0j8 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8200_0_0v (by simp) n8200_0_0t8
private theorem n8200_0_0j9 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8200_0_0v (by simp) n8200_0_0t9
private theorem n8200_0_0j4 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8200_valid endpointValue8201_valid endpointPass8200_4
private theorem n8200_0_0j10 : SpanFeatureComponent (atomOwner ⟨8200,by decide⟩) 133 (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8200_valid endpointValue8201_valid endpointPass8200_10
theorem atomReplay8200 : Numerics.SpanFeatureBounds (atomOwner ⟨8200,by decide⟩) (atomSpan ⟨8200,by decide⟩) (atomLeft ⟨8200,by decide⟩) (atomRight ⟨8200,by decide⟩) := by
  have hs : atomSpan ⟨8200,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8200,by decide⟩ = (⟨1119048497,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8200,by decide⟩ = (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8200_0_0j0
  · exact n8200_0_0j1
  · exact n8200_0_0j2
  · exact n8200_0_0j3
  · exact n8200_0_0j4
  · exact n8200_0_0j5
  · exact n8200_0_0j6
  · exact n8200_0_0j7
  · exact n8200_0_0j8
  · exact n8200_0_0j9
  · exact n8200_0_0j10
private theorem n8201_0_0j0 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8201_0_0v (by simp) n8201_0_0t0
private theorem n8201_0_0j1 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8201_0_0v (by simp) n8201_0_0t1
private theorem n8201_0_0j2 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8201_0_0v (by simp) n8201_0_0t2
private theorem n8201_0_0j3 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8201_0_0v (by simp) n8201_0_0t3
private theorem n8201_0_0j5 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8201_0_0v (by simp) n8201_0_0t5
private theorem n8201_0_0j6 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8201_0_0v (fun _ => activeSpan133) n8201_0_0t6
private theorem n8201_0_0j7 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8201_0_0v (by simp) n8201_0_0t7
private theorem n8201_0_0j8 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8201_0_0v (by simp) n8201_0_0t8
private theorem n8201_0_0j9 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8201_0_0v (by simp) n8201_0_0t9
private theorem n8201_0_0j4 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8201_valid endpointValue8202_valid endpointPass8201_4
private theorem n8201_0_0j10 : SpanFeatureComponent (atomOwner ⟨8201,by decide⟩) 133 (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8201_valid endpointValue8202_valid endpointPass8201_10
theorem atomReplay8201 : Numerics.SpanFeatureBounds (atomOwner ⟨8201,by decide⟩) (atomSpan ⟨8201,by decide⟩) (atomLeft ⟨8201,by decide⟩) (atomRight ⟨8201,by decide⟩) := by
  have hs : atomSpan ⟨8201,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8201,by decide⟩ = (⟨3776843017,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8201,by decide⟩ = (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8201_0_0j0
  · exact n8201_0_0j1
  · exact n8201_0_0j2
  · exact n8201_0_0j3
  · exact n8201_0_0j4
  · exact n8201_0_0j5
  · exact n8201_0_0j6
  · exact n8201_0_0j7
  · exact n8201_0_0j8
  · exact n8201_0_0j9
  · exact n8201_0_0j10
private theorem n8202_0_0j0 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8202_0_0v (by simp) n8202_0_0t0
private theorem n8202_0_0j1 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8202_0_0v (by simp) n8202_0_0t1
private theorem n8202_0_0j2 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8202_0_0v (by simp) n8202_0_0t2
private theorem n8202_0_0j3 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8202_0_0v (by simp) n8202_0_0t3
private theorem n8202_0_0j5 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8202_0_0v (by simp) n8202_0_0t5
private theorem n8202_0_0j6 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8202_0_0v (fun _ => activeSpan133) n8202_0_0t6
private theorem n8202_0_0j7 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8202_0_0v (by simp) n8202_0_0t7
private theorem n8202_0_0j8 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8202_0_0v (by simp) n8202_0_0t8
private theorem n8202_0_0j9 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8202_0_0v (by simp) n8202_0_0t9
private theorem n8202_0_0j4 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8202_valid endpointValue8203_valid endpointPass8202_4
private theorem n8202_0_0j10 : SpanFeatureComponent (atomOwner ⟨8202,by decide⟩) 133 (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) (⟨273217,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8202_valid endpointValue8203_valid endpointPass8202_10
theorem atomReplay8202 : Numerics.SpanFeatureBounds (atomOwner ⟨8202,by decide⟩) (atomSpan ⟨8202,by decide⟩) (atomLeft ⟨8202,by decide⟩) (atomRight ⟨8202,by decide⟩) := by
  have hs : atomSpan ⟨8202,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8202,by decide⟩ = (⟨30215179153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8202,by decide⟩ = (⟨273217,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8202_0_0j0
  · exact n8202_0_0j1
  · exact n8202_0_0j2
  · exact n8202_0_0j3
  · exact n8202_0_0j4
  · exact n8202_0_0j5
  · exact n8202_0_0j6
  · exact n8202_0_0j7
  · exact n8202_0_0j8
  · exact n8202_0_0j9
  · exact n8202_0_0j10
private theorem n8203_0_0j0 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8203_0_0v (by simp) n8203_0_0t0
private theorem n8203_0_0j1 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8203_0_0v (by simp) n8203_0_0t1
private theorem n8203_0_0j2 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8203_0_0v (by simp) n8203_0_0t2
private theorem n8203_0_0j3 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8203_0_0v (by simp) n8203_0_0t3
private theorem n8203_0_0j5 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8203_0_0v (by simp) n8203_0_0t5
private theorem n8203_0_0j6 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8203_0_0v (fun _ => activeSpan133) n8203_0_0t6
private theorem n8203_0_0j7 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8203_0_0v (by simp) n8203_0_0t7
private theorem n8203_0_0j8 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8203_0_0v (by simp) n8203_0_0t8
private theorem n8203_0_0j9 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8203_0_0v (by simp) n8203_0_0t9
private theorem n8203_0_0j4 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8203_valid endpointValue8204_valid endpointPass8203_4
private theorem n8203_0_0j10 : SpanFeatureComponent (atomOwner ⟨8203,by decide⟩) 133 (⟨273217,409600,by decide,by decide⟩ : ℚ) (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8203_valid endpointValue8204_valid endpointPass8203_10
theorem atomReplay8203 : Numerics.SpanFeatureBounds (atomOwner ⟨8203,by decide⟩) (atomSpan ⟨8203,by decide⟩) (atomLeft ⟨8203,by decide⟩) (atomRight ⟨8203,by decide⟩) := by
  have hs : atomSpan ⟨8203,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8203,by decide⟩ = (⟨273217,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8203,by decide⟩ = (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8203_0_0j0
  · exact n8203_0_0j1
  · exact n8203_0_0j2
  · exact n8203_0_0j3
  · exact n8203_0_0j4
  · exact n8203_0_0j5
  · exact n8203_0_0j6
  · exact n8203_0_0j7
  · exact n8203_0_0j8
  · exact n8203_0_0j9
  · exact n8203_0_0j10
private theorem n8204_0_0j0 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8204_0_0v (by simp) n8204_0_0t0
private theorem n8204_0_0j1 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8204_0_0v (by simp) n8204_0_0t1
private theorem n8204_0_0j2 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8204_0_0v (by simp) n8204_0_0t2
private theorem n8204_0_0j3 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8204_0_0v (by simp) n8204_0_0t3
private theorem n8204_0_0j5 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8204_0_0v (by simp) n8204_0_0t5
private theorem n8204_0_0j6 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8204_0_0v (fun _ => activeSpan133) n8204_0_0t6
private theorem n8204_0_0j7 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8204_0_0v (by simp) n8204_0_0t7
private theorem n8204_0_0j8 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8204_0_0v (by simp) n8204_0_0t8
private theorem n8204_0_0j9 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8204_0_0v (by simp) n8204_0_0t9
private theorem n8204_0_0j4 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8204_valid endpointValue8205_valid endpointPass8204_4
private theorem n8204_0_0j10 : SpanFeatureComponent (atomOwner ⟨8204,by decide⟩) 133 (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8204_valid endpointValue8205_valid endpointPass8204_10
theorem atomReplay8204 : Numerics.SpanFeatureBounds (atomOwner ⟨8204,by decide⟩) (atomSpan ⟨8204,by decide⟩) (atomLeft ⟨8204,by decide⟩) (atomRight ⟨8204,by decide⟩) := by
  have hs : atomSpan ⟨8204,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8204,by decide⟩ = (⟨30216050063,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8204,by decide⟩ = (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8204_0_0j0
  · exact n8204_0_0j1
  · exact n8204_0_0j2
  · exact n8204_0_0j3
  · exact n8204_0_0j4
  · exact n8204_0_0j5
  · exact n8204_0_0j6
  · exact n8204_0_0j7
  · exact n8204_0_0j8
  · exact n8204_0_0j9
  · exact n8204_0_0j10
private theorem n8205_0_0j0 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8205_0_0v (by simp) n8205_0_0t0
private theorem n8205_0_0j1 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8205_0_0v (by simp) n8205_0_0t1
private theorem n8205_0_0j2 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8205_0_0v (by simp) n8205_0_0t2
private theorem n8205_0_0j3 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8205_0_0v (by simp) n8205_0_0t3
private theorem n8205_0_0j5 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8205_0_0v (by simp) n8205_0_0t5
private theorem n8205_0_0j6 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8205_0_0v (fun _ => activeSpan133) n8205_0_0t6
private theorem n8205_0_0j7 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8205_0_0v (by simp) n8205_0_0t7
private theorem n8205_0_0j8 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8205_0_0v (by simp) n8205_0_0t8
private theorem n8205_0_0j9 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8205_0_0v (by simp) n8205_0_0t9
private theorem n8205_0_0j4 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8205_valid endpointValue8206_valid endpointPass8205_4
private theorem n8205_0_0j10 : SpanFeatureComponent (atomOwner ⟨8205,by decide⟩) 133 (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8205_valid endpointValue8206_valid endpointPass8205_10
theorem atomReplay8205 : Numerics.SpanFeatureBounds (atomOwner ⟨8205,by decide⟩) (atomSpan ⟨8205,by decide⟩) (atomLeft ⟨8205,by decide⟩) (atomRight ⟨8205,by decide⟩) := by
  have hs : atomSpan ⟨8205,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8205,by decide⟩ = (⟨3777060743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8205,by decide⟩ = (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8205_0_0j0
  · exact n8205_0_0j1
  · exact n8205_0_0j2
  · exact n8205_0_0j3
  · exact n8205_0_0j4
  · exact n8205_0_0j5
  · exact n8205_0_0j6
  · exact n8205_0_0j7
  · exact n8205_0_0j8
  · exact n8205_0_0j9
  · exact n8205_0_0j10
private theorem n8206_0_0j0 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8206_0_0v (by simp) n8206_0_0t0
private theorem n8206_0_0j1 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8206_0_0v (by simp) n8206_0_0t1
private theorem n8206_0_0j2 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8206_0_0v (by simp) n8206_0_0t2
private theorem n8206_0_0j3 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8206_0_0v (by simp) n8206_0_0t3
private theorem n8206_0_0j5 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8206_0_0v (by simp) n8206_0_0t5
private theorem n8206_0_0j6 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8206_0_0v (fun _ => activeSpan133) n8206_0_0t6
private theorem n8206_0_0j7 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8206_0_0v (by simp) n8206_0_0t7
private theorem n8206_0_0j8 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8206_0_0v (by simp) n8206_0_0t8
private theorem n8206_0_0j9 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8206_0_0v (by simp) n8206_0_0t9
private theorem n8206_0_0j4 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8206_valid endpointValue8207_valid endpointPass8206_4
private theorem n8206_0_0j10 : SpanFeatureComponent (atomOwner ⟨8206,by decide⟩) 133 (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) (⟨472146227,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8206_valid endpointValue8207_valid endpointPass8206_10
theorem atomReplay8206 : Numerics.SpanFeatureBounds (atomOwner ⟨8206,by decide⟩) (atomSpan ⟨8206,by decide⟩) (atomLeft ⟨8206,by decide⟩) (atomRight ⟨8206,by decide⟩) := by
  have hs : atomSpan ⟨8206,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8206,by decide⟩ = (⟨1119145263,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8206,by decide⟩ = (⟨472146227,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8206_0_0j0
  · exact n8206_0_0j1
  · exact n8206_0_0j2
  · exact n8206_0_0j3
  · exact n8206_0_0j4
  · exact n8206_0_0j5
  · exact n8206_0_0j6
  · exact n8206_0_0j7
  · exact n8206_0_0j8
  · exact n8206_0_0j9
  · exact n8206_0_0j10
private theorem n8207_0_0j0 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8207_0_0v (by simp) n8207_0_0t0
private theorem n8207_0_0j1 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8207_0_0v (by simp) n8207_0_0t1
private theorem n8207_0_0j2 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8207_0_0v (by simp) n8207_0_0t2
private theorem n8207_0_0j3 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8207_0_0v (by simp) n8207_0_0t3
private theorem n8207_0_0j5 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8207_0_0v (by simp) n8207_0_0t5
private theorem n8207_0_0j6 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8207_0_0v (fun _ => activeSpan133) n8207_0_0t6
private theorem n8207_0_0j7 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8207_0_0v (by simp) n8207_0_0t7
private theorem n8207_0_0j8 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8207_0_0v (by simp) n8207_0_0t8
private theorem n8207_0_0j9 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8207_0_0v (by simp) n8207_0_0t9
private theorem n8207_0_0j4 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8207_valid endpointValue8208_valid endpointPass8207_4
private theorem n8207_0_0j10 : SpanFeatureComponent (atomOwner ⟨8207,by decide⟩) 133 (⟨472146227,707788800,by decide,by decide⟩ : ℚ) (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8207_valid endpointValue8208_valid endpointPass8207_10
theorem atomReplay8207 : Numerics.SpanFeatureBounds (atomOwner ⟨8207,by decide⟩) (atomSpan ⟨8207,by decide⟩) (atomLeft ⟨8207,by decide⟩) (atomRight ⟨8207,by decide⟩) := by
  have hs : atomSpan ⟨8207,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8207,by decide⟩ = (⟨472146227,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8207,by decide⟩ = (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8207_0_0j0
  · exact n8207_0_0j1
  · exact n8207_0_0j2
  · exact n8207_0_0j3
  · exact n8207_0_0j4
  · exact n8207_0_0j5
  · exact n8207_0_0j6
  · exact n8207_0_0j7
  · exact n8207_0_0j8
  · exact n8207_0_0j9
  · exact n8207_0_0j10
private theorem n8208_0_0j0 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8208_0_0v (by simp) n8208_0_0t0
private theorem n8208_0_0j1 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8208_0_0v (by simp) n8208_0_0t1
private theorem n8208_0_0j2 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8208_0_0v (by simp) n8208_0_0t2
private theorem n8208_0_0j3 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8208_0_0v (by simp) n8208_0_0t3
private theorem n8208_0_0j5 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8208_0_0v (by simp) n8208_0_0t5
private theorem n8208_0_0j6 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8208_0_0v (fun _ => activeSpan133) n8208_0_0t6
private theorem n8208_0_0j7 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8208_0_0v (by simp) n8208_0_0t7
private theorem n8208_0_0j8 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8208_0_0v (by simp) n8208_0_0t8
private theorem n8208_0_0j9 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8208_0_0v (by simp) n8208_0_0t9
private theorem n8208_0_0j4 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8208_valid endpointValue8209_valid endpointPass8208_4
private theorem n8208_0_0j10 : SpanFeatureComponent (atomOwner ⟨8208,by decide⟩) 133 (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) (⟨139899223,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8208_valid endpointValue8209_valid endpointPass8208_10
theorem atomReplay8208 : Numerics.SpanFeatureBounds (atomOwner ⟨8208,by decide⟩) (atomSpan ⟨8208,by decide⟩) (atomLeft ⟨8208,by decide⟩) (atomRight ⟨8208,by decide⟩) := by
  have hs : atomSpan ⟨8208,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8208,by decide⟩ = (⟨30217795219,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8208,by decide⟩ = (⟨139899223,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8208_0_0j0
  · exact n8208_0_0j1
  · exact n8208_0_0j2
  · exact n8208_0_0j3
  · exact n8208_0_0j4
  · exact n8208_0_0j5
  · exact n8208_0_0j6
  · exact n8208_0_0j7
  · exact n8208_0_0j8
  · exact n8208_0_0j9
  · exact n8208_0_0j10
private theorem n8209_0_0j0 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8209_0_0v (by simp) n8209_0_0t0
private theorem n8209_0_0j1 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8209_0_0v (by simp) n8209_0_0t1
private theorem n8209_0_0j2 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8209_0_0v (by simp) n8209_0_0t2
private theorem n8209_0_0j3 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8209_0_0v (by simp) n8209_0_0t3
private theorem n8209_0_0j5 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8209_0_0v (by simp) n8209_0_0t5
private theorem n8209_0_0j6 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8209_0_0v (fun _ => activeSpan133) n8209_0_0t6
private theorem n8209_0_0j7 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8209_0_0v (by simp) n8209_0_0t7
private theorem n8209_0_0j8 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8209_0_0v (by simp) n8209_0_0t8
private theorem n8209_0_0j9 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8209_0_0v (by simp) n8209_0_0t9
private theorem n8209_0_0j4 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8209_valid endpointValue8210_valid endpointPass8209_4
private theorem n8209_0_0j10 : SpanFeatureComponent (atomOwner ⟨8209,by decide⟩) 133 (⟨139899223,209715200,by decide,by decide⟩ : ℚ) (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8209_valid endpointValue8210_valid endpointPass8209_10
theorem atomReplay8209 : Numerics.SpanFeatureBounds (atomOwner ⟨8209,by decide⟩) (atomSpan ⟨8209,by decide⟩) (atomLeft ⟨8209,by decide⟩) (atomRight ⟨8209,by decide⟩) := by
  have hs : atomSpan ⟨8209,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8209,by decide⟩ = (⟨139899223,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8209,by decide⟩ = (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8209_0_0j0
  · exact n8209_0_0j1
  · exact n8209_0_0j2
  · exact n8209_0_0j3
  · exact n8209_0_0j4
  · exact n8209_0_0j5
  · exact n8209_0_0j6
  · exact n8209_0_0j7
  · exact n8209_0_0j8
  · exact n8209_0_0j9
  · exact n8209_0_0j10
private theorem n8210_0_0j0 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8210_0_0v (by simp) n8210_0_0t0
private theorem n8210_0_0j1 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8210_0_0v (by simp) n8210_0_0t1
private theorem n8210_0_0j2 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8210_0_0v (by simp) n8210_0_0t2
private theorem n8210_0_0j3 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8210_0_0v (by simp) n8210_0_0t3
private theorem n8210_0_0j5 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8210_0_0v (by simp) n8210_0_0t5
private theorem n8210_0_0j6 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8210_0_0v (fun _ => activeSpan133) n8210_0_0t6
private theorem n8210_0_0j7 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8210_0_0v (by simp) n8210_0_0t7
private theorem n8210_0_0j8 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8210_0_0v (by simp) n8210_0_0t8
private theorem n8210_0_0j9 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8210_0_0v (by simp) n8210_0_0t9
private theorem n8210_0_0j4 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8210_valid endpointValue8211_valid endpointPass8210_4
private theorem n8210_0_0j10 : SpanFeatureComponent (atomOwner ⟨8210,by decide⟩) 133 (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) (⟨59021693,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8210_valid endpointValue8211_valid endpointPass8210_10
theorem atomReplay8210 : Numerics.SpanFeatureBounds (atomOwner ⟨8210,by decide⟩) (atomSpan ⟨8210,by decide⟩) (atomLeft ⟨8210,by decide⟩) (atomRight ⟨8210,by decide⟩) := by
  have hs : atomSpan ⟨8210,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8210,by decide⟩ = (⟨30218669369,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8210,by decide⟩ = (⟨59021693,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8210_0_0j0
  · exact n8210_0_0j1
  · exact n8210_0_0j2
  · exact n8210_0_0j3
  · exact n8210_0_0j4
  · exact n8210_0_0j5
  · exact n8210_0_0j6
  · exact n8210_0_0j7
  · exact n8210_0_0j8
  · exact n8210_0_0j9
  · exact n8210_0_0j10
private theorem n8211_0_0j0 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8211_0_0v (by simp) n8211_0_0t0
private theorem n8211_0_0j1 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8211_0_0v (by simp) n8211_0_0t1
private theorem n8211_0_0j2 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8211_0_0v (by simp) n8211_0_0t2
private theorem n8211_0_0j3 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8211_0_0v (by simp) n8211_0_0t3
private theorem n8211_0_0j5 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8211_0_0v (by simp) n8211_0_0t5
private theorem n8211_0_0j6 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8211_0_0v (fun _ => activeSpan133) n8211_0_0t6
private theorem n8211_0_0j7 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8211_0_0v (by simp) n8211_0_0t7
private theorem n8211_0_0j8 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8211_0_0v (by simp) n8211_0_0t8
private theorem n8211_0_0j9 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8211_0_0v (by simp) n8211_0_0t9
private theorem n8211_0_0j4 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8211_valid endpointValue8212_valid endpointPass8211_4
private theorem n8211_0_0j10 : SpanFeatureComponent (atomOwner ⟨8211,by decide⟩) 133 (⟨59021693,88473600,by decide,by decide⟩ : ℚ) (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8211_valid endpointValue8212_valid endpointPass8211_10
theorem atomReplay8211 : Numerics.SpanFeatureBounds (atomOwner ⟨8211,by decide⟩) (atomSpan ⟨8211,by decide⟩) (atomLeft ⟨8211,by decide⟩) (atomRight ⟨8211,by decide⟩) := by
  have hs : atomSpan ⟨8211,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8211,by decide⟩ = (⟨59021693,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8211,by decide⟩ = (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8211_0_0j0
  · exact n8211_0_0j1
  · exact n8211_0_0j2
  · exact n8211_0_0j3
  · exact n8211_0_0j4
  · exact n8211_0_0j5
  · exact n8211_0_0j6
  · exact n8211_0_0j7
  · exact n8211_0_0j8
  · exact n8211_0_0j9
  · exact n8211_0_0j10
private theorem n8212_0_0j0 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8212_0_0v (by simp) n8212_0_0t0
private theorem n8212_0_0j1 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8212_0_0v (by simp) n8212_0_0t1
private theorem n8212_0_0j2 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8212_0_0v (by simp) n8212_0_0t2
private theorem n8212_0_0j3 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8212_0_0v (by simp) n8212_0_0t3
private theorem n8212_0_0j5 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8212_0_0v (by simp) n8212_0_0t5
private theorem n8212_0_0j6 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8212_0_0v (fun _ => activeSpan133) n8212_0_0t6
private theorem n8212_0_0j7 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8212_0_0v (by simp) n8212_0_0t7
private theorem n8212_0_0j8 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8212_0_0v (by simp) n8212_0_0t8
private theorem n8212_0_0j9 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8212_0_0v (by simp) n8212_0_0t9
private theorem n8212_0_0j4 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8212_valid endpointValue8213_valid endpointPass8212_4
private theorem n8212_0_0j10 : SpanFeatureComponent (atomOwner ⟨8212,by decide⟩) 133 (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8212_valid endpointValue8213_valid endpointPass8212_10
theorem atomReplay8212 : Numerics.SpanFeatureBounds (atomOwner ⟨8212,by decide⟩) (atomSpan ⟨8212,by decide⟩) (atomLeft ⟨8212,by decide⟩) (atomRight ⟨8212,by decide⟩) := by
  have hs : atomSpan ⟨8212,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8212,by decide⟩ = (⟨1119242389,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8212,by decide⟩ = (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8212_0_0j0
  · exact n8212_0_0j1
  · exact n8212_0_0j2
  · exact n8212_0_0j3
  · exact n8212_0_0j4
  · exact n8212_0_0j5
  · exact n8212_0_0j6
  · exact n8212_0_0j7
  · exact n8212_0_0j8
  · exact n8212_0_0j9
  · exact n8212_0_0j10
private theorem n8213_0_0j0 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8213_0_0v (by simp) n8213_0_0t0
private theorem n8213_0_0j1 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8213_0_0v (by simp) n8213_0_0t1
private theorem n8213_0_0j2 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8213_0_0v (by simp) n8213_0_0t2
private theorem n8213_0_0j3 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8213_0_0v (by simp) n8213_0_0t3
private theorem n8213_0_0j5 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8213_0_0v (by simp) n8213_0_0t5
private theorem n8213_0_0j6 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8213_0_0v (fun _ => activeSpan133) n8213_0_0t6
private theorem n8213_0_0j7 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8213_0_0v (by simp) n8213_0_0t7
private theorem n8213_0_0j8 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8213_0_0v (by simp) n8213_0_0t8
private theorem n8213_0_0j9 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8213_0_0v (by simp) n8213_0_0t9
private theorem n8213_0_0j4 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8213_valid endpointValue8214_valid endpointPass8213_4
private theorem n8213_0_0j10 : SpanFeatureComponent (atomOwner ⟨8213,by decide⟩) 133 (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8213_valid endpointValue8214_valid endpointPass8213_10
theorem atomReplay8213 : Numerics.SpanFeatureBounds (atomOwner ⟨8213,by decide⟩) (atomSpan ⟨8213,by decide⟩) (atomLeft ⟨8213,by decide⟩) (atomRight ⟨8213,by decide⟩) := by
  have hs : atomSpan ⟨8213,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8213,by decide⟩ = (⟨3777497803,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8213,by decide⟩ = (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8213_0_0j0
  · exact n8213_0_0j1
  · exact n8213_0_0j2
  · exact n8213_0_0j3
  · exact n8213_0_0j4
  · exact n8213_0_0j5
  · exact n8213_0_0j6
  · exact n8213_0_0j7
  · exact n8213_0_0j8
  · exact n8213_0_0j9
  · exact n8213_0_0j10
private theorem n8214_0_0j0 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8214_0_0v (by simp) n8214_0_0t0
private theorem n8214_0_0j1 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8214_0_0v (by simp) n8214_0_0t1
private theorem n8214_0_0j2 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8214_0_0v (by simp) n8214_0_0t2
private theorem n8214_0_0j3 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8214_0_0v (by simp) n8214_0_0t3
private theorem n8214_0_0j5 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8214_0_0v (by simp) n8214_0_0t5
private theorem n8214_0_0j6 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8214_0_0v (fun _ => activeSpan133) n8214_0_0t6
private theorem n8214_0_0j7 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8214_0_0v (by simp) n8214_0_0t7
private theorem n8214_0_0j8 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8214_0_0v (by simp) n8214_0_0t8
private theorem n8214_0_0j9 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8214_0_0v (by simp) n8214_0_0t9
private theorem n8214_0_0j4 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8214_valid endpointValue8215_valid endpointPass8214_4
private theorem n8214_0_0j10 : SpanFeatureComponent (atomOwner ⟨8214,by decide⟩) 133 (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) (⟨17488923,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8214_valid endpointValue8215_valid endpointPass8214_10
theorem atomReplay8214 : Numerics.SpanFeatureBounds (atomOwner ⟨8214,by decide⟩) (atomSpan ⟨8214,by decide⟩) (atomLeft ⟨8214,by decide⟩) (atomRight ⟨8214,by decide⟩) := by
  have hs : atomSpan ⟨8214,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8214,by decide⟩ = (⟨30220420573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8214,by decide⟩ = (⟨17488923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8214_0_0j0
  · exact n8214_0_0j1
  · exact n8214_0_0j2
  · exact n8214_0_0j3
  · exact n8214_0_0j4
  · exact n8214_0_0j5
  · exact n8214_0_0j6
  · exact n8214_0_0j7
  · exact n8214_0_0j8
  · exact n8214_0_0j9
  · exact n8214_0_0j10
private theorem n8215_0_0j0 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8215_0_0v (by simp) n8215_0_0t0
private theorem n8215_0_0j1 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8215_0_0v (by simp) n8215_0_0t1
private theorem n8215_0_0j2 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8215_0_0v (by simp) n8215_0_0t2
private theorem n8215_0_0j3 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8215_0_0v (by simp) n8215_0_0t3
private theorem n8215_0_0j5 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8215_0_0v (by simp) n8215_0_0t5
private theorem n8215_0_0j6 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8215_0_0v (fun _ => activeSpan133) n8215_0_0t6
private theorem n8215_0_0j7 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8215_0_0v (by simp) n8215_0_0t7
private theorem n8215_0_0j8 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8215_0_0v (by simp) n8215_0_0t8
private theorem n8215_0_0j9 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8215_0_0v (by simp) n8215_0_0t9
private theorem n8215_0_0j4 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8215_valid endpointValue8216_valid endpointPass8215_4
private theorem n8215_0_0j10 : SpanFeatureComponent (atomOwner ⟨8215,by decide⟩) 133 (⟨17488923,26214400,by decide,by decide⟩ : ℚ) (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8215_valid endpointValue8216_valid endpointPass8215_10
theorem atomReplay8215 : Numerics.SpanFeatureBounds (atomOwner ⟨8215,by decide⟩) (atomSpan ⟨8215,by decide⟩) (atomLeft ⟨8215,by decide⟩) (atomRight ⟨8215,by decide⟩) := by
  have hs : atomSpan ⟨8215,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8215,by decide⟩ = (⟨17488923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8215,by decide⟩ = (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8215_0_0j0
  · exact n8215_0_0j1
  · exact n8215_0_0j2
  · exact n8215_0_0j3
  · exact n8215_0_0j4
  · exact n8215_0_0j5
  · exact n8215_0_0j6
  · exact n8215_0_0j7
  · exact n8215_0_0j8
  · exact n8215_0_0j9
  · exact n8215_0_0j10
private theorem n8216_0_0j0 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8216_0_0v (by simp) n8216_0_0t0
private theorem n8216_0_0j1 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8216_0_0v (by simp) n8216_0_0t1
private theorem n8216_0_0j2 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8216_0_0v (by simp) n8216_0_0t2
private theorem n8216_0_0j3 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8216_0_0v (by simp) n8216_0_0t3
private theorem n8216_0_0j5 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8216_0_0v (by simp) n8216_0_0t5
private theorem n8216_0_0j6 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8216_0_0v (fun _ => activeSpan133) n8216_0_0t6
private theorem n8216_0_0j7 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8216_0_0v (by simp) n8216_0_0t7
private theorem n8216_0_0j8 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8216_0_0v (by simp) n8216_0_0t8
private theorem n8216_0_0j9 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8216_0_0v (by simp) n8216_0_0t9
private theorem n8216_0_0j4 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8216_valid endpointValue8217_valid endpointPass8216_4
private theorem n8216_0_0j10 : SpanFeatureComponent (atomOwner ⟨8216,by decide⟩) 133 (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8216_valid endpointValue8217_valid endpointPass8216_10
theorem atomReplay8216 : Numerics.SpanFeatureBounds (atomOwner ⟨8216,by decide⟩) (atomSpan ⟨8216,by decide⟩) (atomLeft ⟨8216,by decide⟩) (atomRight ⟨8216,by decide⟩) := by
  have hs : atomSpan ⟨8216,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8216,by decide⟩ = (⟨30221297531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8216,by decide⟩ = (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8216_0_0j0
  · exact n8216_0_0j1
  · exact n8216_0_0j2
  · exact n8216_0_0j3
  · exact n8216_0_0j4
  · exact n8216_0_0j5
  · exact n8216_0_0j6
  · exact n8216_0_0j7
  · exact n8216_0_0j8
  · exact n8216_0_0j9
  · exact n8216_0_0j10
private theorem n8217_0_0j0 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8217_0_0v (by simp) n8217_0_0t0
private theorem n8217_0_0j1 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8217_0_0v (by simp) n8217_0_0t1
private theorem n8217_0_0j2 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8217_0_0v (by simp) n8217_0_0t2
private theorem n8217_0_0j3 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8217_0_0v (by simp) n8217_0_0t3
private theorem n8217_0_0j5 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8217_0_0v (by simp) n8217_0_0t5
private theorem n8217_0_0j6 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8217_0_0v (fun _ => activeSpan133) n8217_0_0t6
private theorem n8217_0_0j7 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8217_0_0v (by simp) n8217_0_0t7
private theorem n8217_0_0j8 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8217_0_0v (by simp) n8217_0_0t8
private theorem n8217_0_0j9 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8217_0_0v (by simp) n8217_0_0t9
private theorem n8217_0_0j4 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8217_valid endpointValue8218_valid endpointPass8217_4
private theorem n8217_0_0j10 : SpanFeatureComponent (atomOwner ⟨8217,by decide⟩) 133 (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8217_valid endpointValue8218_valid endpointPass8217_10
theorem atomReplay8217 : Numerics.SpanFeatureBounds (atomOwner ⟨8217,by decide⟩) (atomSpan ⟨8217,by decide⟩) (atomLeft ⟨8217,by decide⟩) (atomRight ⟨8217,by decide⟩) := by
  have hs : atomSpan ⟨8217,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8217,by decide⟩ = (⟨3777717041,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8217,by decide⟩ = (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8217_0_0j0
  · exact n8217_0_0j1
  · exact n8217_0_0j2
  · exact n8217_0_0j3
  · exact n8217_0_0j4
  · exact n8217_0_0j5
  · exact n8217_0_0j6
  · exact n8217_0_0j7
  · exact n8217_0_0j8
  · exact n8217_0_0j9
  · exact n8217_0_0j10
private theorem n8218_0_0j0 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8218_0_0v (by simp) n8218_0_0t0
private theorem n8218_0_0j1 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8218_0_0v (by simp) n8218_0_0t1
private theorem n8218_0_0j2 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8218_0_0v (by simp) n8218_0_0t2
private theorem n8218_0_0j3 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8218_0_0v (by simp) n8218_0_0t3
private theorem n8218_0_0j5 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8218_0_0v (by simp) n8218_0_0t5
private theorem n8218_0_0j6 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8218_0_0v (fun _ => activeSpan133) n8218_0_0t6
private theorem n8218_0_0j7 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8218_0_0v (by simp) n8218_0_0t7
private theorem n8218_0_0j8 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8218_0_0v (by simp) n8218_0_0t8
private theorem n8218_0_0j9 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8218_0_0v (by simp) n8218_0_0t9
private theorem n8218_0_0j4 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8218_valid endpointValue8219_valid endpointPass8218_4
private theorem n8218_0_0j10 : SpanFeatureComponent (atomOwner ⟨8218,by decide⟩) 133 (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) (⟨922321,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8218_valid endpointValue8219_valid endpointPass8218_10
theorem atomReplay8218 : Numerics.SpanFeatureBounds (atomOwner ⟨8218,by decide⟩) (atomSpan ⟨8218,by decide⟩) (atomLeft ⟨8218,by decide⟩) (atomRight ⟨8218,by decide⟩) := by
  have hs : atomSpan ⟨8218,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8218,by decide⟩ = (⟨1119339827,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8218,by decide⟩ = (⟨922321,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8218_0_0j0
  · exact n8218_0_0j1
  · exact n8218_0_0j2
  · exact n8218_0_0j3
  · exact n8218_0_0j4
  · exact n8218_0_0j5
  · exact n8218_0_0j6
  · exact n8218_0_0j7
  · exact n8218_0_0j8
  · exact n8218_0_0j9
  · exact n8218_0_0j10
private theorem n8219_0_0j0 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8219_0_0v (by simp) n8219_0_0t0
private theorem n8219_0_0j1 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8219_0_0v (by simp) n8219_0_0t1
private theorem n8219_0_0j2 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8219_0_0v (by simp) n8219_0_0t2
private theorem n8219_0_0j3 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8219_0_0v (by simp) n8219_0_0t3
private theorem n8219_0_0j5 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8219_0_0v (by simp) n8219_0_0t5
private theorem n8219_0_0j6 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8219_0_0v (fun _ => activeSpan133) n8219_0_0t6
private theorem n8219_0_0j7 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8219_0_0v (by simp) n8219_0_0t7
private theorem n8219_0_0j8 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8219_0_0v (by simp) n8219_0_0t8
private theorem n8219_0_0j9 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8219_0_0v (by simp) n8219_0_0t9
private theorem n8219_0_0j4 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8219_valid endpointValue8220_valid endpointPass8219_4
private theorem n8219_0_0j10 : SpanFeatureComponent (atomOwner ⟨8219,by decide⟩) 133 (⟨922321,1382400,by decide,by decide⟩ : ℚ) (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8219_valid endpointValue8220_valid endpointPass8219_10
theorem atomReplay8219 : Numerics.SpanFeatureBounds (atomOwner ⟨8219,by decide⟩) (atomSpan ⟨8219,by decide⟩) (atomLeft ⟨8219,by decide⟩) (atomRight ⟨8219,by decide⟩) := by
  have hs : atomSpan ⟨8219,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8219,by decide⟩ = (⟨922321,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8219,by decide⟩ = (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8219_0_0j0
  · exact n8219_0_0j1
  · exact n8219_0_0j2
  · exact n8219_0_0j3
  · exact n8219_0_0j4
  · exact n8219_0_0j5
  · exact n8219_0_0j6
  · exact n8219_0_0j7
  · exact n8219_0_0j8
  · exact n8219_0_0j9
  · exact n8219_0_0j10
private theorem n8220_0_0j0 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8220_0_0v (by simp) n8220_0_0t0
private theorem n8220_0_0j1 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8220_0_0v (by simp) n8220_0_0t1
private theorem n8220_0_0j2 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8220_0_0v (by simp) n8220_0_0t2
private theorem n8220_0_0j3 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8220_0_0v (by simp) n8220_0_0t3
private theorem n8220_0_0j5 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8220_0_0v (by simp) n8220_0_0t5
private theorem n8220_0_0j6 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8220_0_0v (fun _ => activeSpan133) n8220_0_0t6
private theorem n8220_0_0j7 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8220_0_0v (by simp) n8220_0_0t7
private theorem n8220_0_0j8 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8220_0_0v (by simp) n8220_0_0t8
private theorem n8220_0_0j9 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8220_0_0v (by simp) n8220_0_0t9
private theorem n8220_0_0j4 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8220_valid endpointValue8221_valid endpointPass8220_4
private theorem n8220_0_0j10 : SpanFeatureComponent (atomOwner ⟨8220,by decide⟩) 133 (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) (⟨139923581,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8220_valid endpointValue8221_valid endpointPass8220_10
theorem atomReplay8220 : Numerics.SpanFeatureBounds (atomOwner ⟨8220,by decide⟩) (atomSpan ⟨8220,by decide⟩) (atomLeft ⟨8220,by decide⟩) (atomRight ⟨8220,by decide⟩) := by
  have hs : atomSpan ⟨8220,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8220,by decide⟩ = (⟨30223053919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8220,by decide⟩ = (⟨139923581,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8220_0_0j0
  · exact n8220_0_0j1
  · exact n8220_0_0j2
  · exact n8220_0_0j3
  · exact n8220_0_0j4
  · exact n8220_0_0j5
  · exact n8220_0_0j6
  · exact n8220_0_0j7
  · exact n8220_0_0j8
  · exact n8220_0_0j9
  · exact n8220_0_0j10
private theorem n8221_0_0j0 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8221_0_0v (by simp) n8221_0_0t0
private theorem n8221_0_0j1 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8221_0_0v (by simp) n8221_0_0t1
private theorem n8221_0_0j2 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8221_0_0v (by simp) n8221_0_0t2
private theorem n8221_0_0j3 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8221_0_0v (by simp) n8221_0_0t3
private theorem n8221_0_0j5 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8221_0_0v (by simp) n8221_0_0t5
private theorem n8221_0_0j6 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8221_0_0v (fun _ => activeSpan133) n8221_0_0t6
private theorem n8221_0_0j7 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8221_0_0v (by simp) n8221_0_0t7
private theorem n8221_0_0j8 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8221_0_0v (by simp) n8221_0_0t8
private theorem n8221_0_0j9 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8221_0_0v (by simp) n8221_0_0t9
private theorem n8221_0_0j4 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8221_valid endpointValue8222_valid endpointPass8221_4
private theorem n8221_0_0j10 : SpanFeatureComponent (atomOwner ⟨8221,by decide⟩) 133 (⟨139923581,209715200,by decide,by decide⟩ : ℚ) (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8221_valid endpointValue8222_valid endpointPass8221_10
theorem atomReplay8221 : Numerics.SpanFeatureBounds (atomOwner ⟨8221,by decide⟩) (atomSpan ⟨8221,by decide⟩) (atomLeft ⟨8221,by decide⟩) (atomRight ⟨8221,by decide⟩) := by
  have hs : atomSpan ⟨8221,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8221,by decide⟩ = (⟨139923581,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8221,by decide⟩ = (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8221_0_0j0
  · exact n8221_0_0j1
  · exact n8221_0_0j2
  · exact n8221_0_0j3
  · exact n8221_0_0j4
  · exact n8221_0_0j5
  · exact n8221_0_0j6
  · exact n8221_0_0j7
  · exact n8221_0_0j8
  · exact n8221_0_0j9
  · exact n8221_0_0j10
private theorem n8222_0_0j0 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8222_0_0v (by simp) n8222_0_0t0
private theorem n8222_0_0j1 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8222_0_0v (by simp) n8222_0_0t1
private theorem n8222_0_0j2 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8222_0_0v (by simp) n8222_0_0t2
private theorem n8222_0_0j3 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8222_0_0v (by simp) n8222_0_0t3
private theorem n8222_0_0j5 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8222_0_0v (by simp) n8222_0_0t5
private theorem n8222_0_0j6 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8222_0_0v (fun _ => activeSpan133) n8222_0_0t6
private theorem n8222_0_0j7 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8222_0_0v (by simp) n8222_0_0t7
private theorem n8222_0_0j8 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8222_0_0v (by simp) n8222_0_0t8
private theorem n8222_0_0j9 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8222_0_0v (by simp) n8222_0_0t9
private theorem n8222_0_0j4 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8222_valid endpointValue8223_valid endpointPass8222_4
private theorem n8222_0_0j10 : SpanFeatureComponent (atomOwner ⟨8222,by decide⟩) 133 (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) (⟨472255831,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8222_valid endpointValue8223_valid endpointPass8222_10
theorem atomReplay8222 : Numerics.SpanFeatureBounds (atomOwner ⟨8222,by decide⟩) (atomSpan ⟨8222,by decide⟩) (atomLeft ⟨8222,by decide⟩) (atomRight ⟨8222,by decide⟩) := by
  have hs : atomSpan ⟨8222,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8222,by decide⟩ = (⟨30223933253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8222,by decide⟩ = (⟨472255831,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8222_0_0j0
  · exact n8222_0_0j1
  · exact n8222_0_0j2
  · exact n8222_0_0j3
  · exact n8222_0_0j4
  · exact n8222_0_0j5
  · exact n8222_0_0j6
  · exact n8222_0_0j7
  · exact n8222_0_0j8
  · exact n8222_0_0j9
  · exact n8222_0_0j10
private theorem n8223_0_0j0 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8223_0_0v (by simp) n8223_0_0t0
private theorem n8223_0_0j1 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8223_0_0v (by simp) n8223_0_0t1
private theorem n8223_0_0j2 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8223_0_0v (by simp) n8223_0_0t2
private theorem n8223_0_0j3 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8223_0_0v (by simp) n8223_0_0t3
private theorem n8223_0_0j5 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8223_0_0v (by simp) n8223_0_0t5
private theorem n8223_0_0j6 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8223_0_0v (fun _ => activeSpan133) n8223_0_0t6
private theorem n8223_0_0j7 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8223_0_0v (by simp) n8223_0_0t7
private theorem n8223_0_0j8 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8223_0_0v (by simp) n8223_0_0t8
private theorem n8223_0_0j9 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8223_0_0v (by simp) n8223_0_0t9
private theorem n8223_0_0j4 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8223_valid endpointValue8224_valid endpointPass8223_4
private theorem n8223_0_0j10 : SpanFeatureComponent (atomOwner ⟨8223,by decide⟩) 133 (⟨472255831,707788800,by decide,by decide⟩ : ℚ) (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8223_valid endpointValue8224_valid endpointPass8223_10
theorem atomReplay8223 : Numerics.SpanFeatureBounds (atomOwner ⟨8223,by decide⟩) (atomSpan ⟨8223,by decide⟩) (atomLeft ⟨8223,by decide⟩) (atomRight ⟨8223,by decide⟩) := by
  have hs : atomSpan ⟨8223,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8223,by decide⟩ = (⟨472255831,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8223,by decide⟩ = (⟨1119437529,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8223_0_0j0
  · exact n8223_0_0j1
  · exact n8223_0_0j2
  · exact n8223_0_0j3
  · exact n8223_0_0j4
  · exact n8223_0_0j5
  · exact n8223_0_0j6
  · exact n8223_0_0j7
  · exact n8223_0_0j8
  · exact n8223_0_0j9
  · exact n8223_0_0j10

theorem replayPart256 : CoversIndices AtomReplayed 8192 8224 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8192 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8192
  · intro h
    exact atomReplay8193
  · intro h
    exact atomReplay8194
  · intro h
    exact atomReplay8195
  · intro h
    exact atomReplay8196
  · intro h
    exact atomReplay8197
  · intro h
    exact atomReplay8198
  · intro h
    exact atomReplay8199
  · intro h
    exact atomReplay8200
  · intro h
    exact atomReplay8201
  · intro h
    exact atomReplay8202
  · intro h
    exact atomReplay8203
  · intro h
    exact atomReplay8204
  · intro h
    exact atomReplay8205
  · intro h
    exact atomReplay8206
  · intro h
    exact atomReplay8207
  · intro h
    exact atomReplay8208
  · intro h
    exact atomReplay8209
  · intro h
    exact atomReplay8210
  · intro h
    exact atomReplay8211
  · intro h
    exact atomReplay8212
  · intro h
    exact atomReplay8213
  · intro h
    exact atomReplay8214
  · intro h
    exact atomReplay8215
  · intro h
    exact atomReplay8216
  · intro h
    exact atomReplay8217
  · intro h
    exact atomReplay8218
  · intro h
    exact atomReplay8219
  · intro h
    exact atomReplay8220
  · intro h
    exact atomReplay8221
  · intro h
    exact atomReplay8222
  · intro h
    exact atomReplay8223
end Frankl.CertificateFeature
