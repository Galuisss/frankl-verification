import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part287
import Frankl.CertificateFeatureReplay.Part285
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9184_0_0j0 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9184_0_0v (by simp) n9184_0_0t0
private theorem n9184_0_0j1 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9184_0_0v (by simp) n9184_0_0t1
private theorem n9184_0_0j2 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9184_0_0v (by simp) n9184_0_0t2
private theorem n9184_0_0j3 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9184_0_0v (by simp) n9184_0_0t3
private theorem n9184_0_0j5 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9184_0_0v (by simp) n9184_0_0t5
private theorem n9184_0_0j6 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9184_0_0v (fun _ => activeSpan135) n9184_0_0t6
private theorem n9184_0_0j7 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9184_0_0v (by simp) n9184_0_0t7
private theorem n9184_0_0j8 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9184_0_0v (by simp) n9184_0_0t8
private theorem n9184_0_0j9 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9184_0_0v (by simp) n9184_0_0t9
private theorem n9184_0_0j4 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9184_valid endpointValue9185_valid endpointPass9184_4
private theorem n9184_0_0j10 : SpanFeatureComponent (atomOwner ⟨9184,by decide⟩) 135 (⟨95584363,141557760,by decide,by decide⟩ : ℚ) (⟨59741819,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9184_valid endpointValue9185_valid endpointPass9184_10
theorem atomReplay9184 : Numerics.SpanFeatureBounds (atomOwner ⟨9184,by decide⟩) (atomSpan ⟨9184,by decide⟩) (atomLeft ⟨9184,by decide⟩) (atomRight ⟨9184,by decide⟩) := by
  have hs : atomSpan ⟨9184,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9184,by decide⟩ = (⟨95584363,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9184,by decide⟩ = (⟨59741819,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9184_0_0j0
  · exact n9184_0_0j1
  · exact n9184_0_0j2
  · exact n9184_0_0j3
  · exact n9184_0_0j4
  · exact n9184_0_0j5
  · exact n9184_0_0j6
  · exact n9184_0_0j7
  · exact n9184_0_0j8
  · exact n9184_0_0j9
  · exact n9184_0_0j10
private theorem n9185_0_0j0 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9185_0_0v (by simp) n9185_0_0t0
private theorem n9185_0_0j1 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9185_0_0v (by simp) n9185_0_0t1
private theorem n9185_0_0j2 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9185_0_0v (by simp) n9185_0_0t2
private theorem n9185_0_0j3 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9185_0_0v (by simp) n9185_0_0t3
private theorem n9185_0_0j5 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9185_0_0v (by simp) n9185_0_0t5
private theorem n9185_0_0j6 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9185_0_0v (fun _ => activeSpan135) n9185_0_0t6
private theorem n9185_0_0j7 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9185_0_0v (by simp) n9185_0_0t7
private theorem n9185_0_0j8 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9185_0_0v (by simp) n9185_0_0t8
private theorem n9185_0_0j9 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9185_0_0v (by simp) n9185_0_0t9
private theorem n9185_0_0j4 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9185_valid endpointValue9186_valid endpointPass9185_4
private theorem n9185_0_0j10 : SpanFeatureComponent (atomOwner ⟨9185,by decide⟩) 135 (⟨59741819,88473600,by decide,by decide⟩ : ℚ) (⟨17701767,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9185_valid endpointValue9186_valid endpointPass9185_10
theorem atomReplay9185 : Numerics.SpanFeatureBounds (atomOwner ⟨9185,by decide⟩) (atomSpan ⟨9185,by decide⟩) (atomLeft ⟨9185,by decide⟩) (atomRight ⟨9185,by decide⟩) := by
  have hs : atomSpan ⟨9185,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9185,by decide⟩ = (⟨59741819,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9185,by decide⟩ = (⟨17701767,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9185_0_0j0
  · exact n9185_0_0j1
  · exact n9185_0_0j2
  · exact n9185_0_0j3
  · exact n9185_0_0j4
  · exact n9185_0_0j5
  · exact n9185_0_0j6
  · exact n9185_0_0j7
  · exact n9185_0_0j8
  · exact n9185_0_0j9
  · exact n9185_0_0j10
private theorem n9186_0_0j0 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9186_0_0v (by simp) n9186_0_0t0
private theorem n9186_0_0j1 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9186_0_0v (by simp) n9186_0_0t1
private theorem n9186_0_0j2 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9186_0_0v (by simp) n9186_0_0t2
private theorem n9186_0_0j3 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9186_0_0v (by simp) n9186_0_0t3
private theorem n9186_0_0j5 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9186_0_0v (by simp) n9186_0_0t5
private theorem n9186_0_0j6 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9186_0_0v (fun _ => activeSpan135) n9186_0_0t6
private theorem n9186_0_0j7 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9186_0_0v (by simp) n9186_0_0t7
private theorem n9186_0_0j8 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9186_0_0v (by simp) n9186_0_0t8
private theorem n9186_0_0j9 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9186_0_0v (by simp) n9186_0_0t9
private theorem n9186_0_0j4 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9186_valid endpointValue9187_valid endpointPass9186_4
private theorem n9186_0_0j10 : SpanFeatureComponent (atomOwner ⟨9186,by decide⟩) 135 (⟨17701767,26214400,by decide,by decide⟩ : ℚ) (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9186_valid endpointValue9187_valid endpointPass9186_10
theorem atomReplay9186 : Numerics.SpanFeatureBounds (atomOwner ⟨9186,by decide⟩) (atomSpan ⟨9186,by decide⟩) (atomLeft ⟨9186,by decide⟩) (atomRight ⟨9186,by decide⟩) := by
  have hs : atomSpan ⟨9186,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9186,by decide⟩ = (⟨17701767,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9186,by decide⟩ = (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9186_0_0j0
  · exact n9186_0_0j1
  · exact n9186_0_0j2
  · exact n9186_0_0j3
  · exact n9186_0_0j4
  · exact n9186_0_0j5
  · exact n9186_0_0j6
  · exact n9186_0_0j7
  · exact n9186_0_0j8
  · exact n9186_0_0j9
  · exact n9186_0_0j10
private theorem n9187_0_0j0 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9187_0_0v (by simp) n9187_0_0t0
private theorem n9187_0_0j1 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9187_0_0v (by simp) n9187_0_0t1
private theorem n9187_0_0j2 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9187_0_0v (by simp) n9187_0_0t2
private theorem n9187_0_0j3 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9187_0_0v (by simp) n9187_0_0t3
private theorem n9187_0_0j5 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9187_0_0v (by simp) n9187_0_0t5
private theorem n9187_0_0j6 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9187_0_0v (fun _ => activeSpan135) n9187_0_0t6
private theorem n9187_0_0j7 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9187_0_0v (by simp) n9187_0_0t7
private theorem n9187_0_0j8 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9187_0_0v (by simp) n9187_0_0t8
private theorem n9187_0_0j9 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9187_0_0v (by simp) n9187_0_0t9
private theorem n9187_0_0j4 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9187_valid endpointValue9188_valid endpointPass9187_4
private theorem n9187_0_0j10 : SpanFeatureComponent (atomOwner ⟨9187,by decide⟩) 135 (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) (⟨1493629,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9187_valid endpointValue9188_valid endpointPass9187_10
theorem atomReplay9187 : Numerics.SpanFeatureBounds (atomOwner ⟨9187,by decide⟩) (atomSpan ⟨9187,by decide⟩) (atomLeft ⟨9187,by decide⟩) (atomRight ⟨9187,by decide⟩) := by
  have hs : atomSpan ⟨9187,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9187,by decide⟩ = (⟨764727109,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9187,by decide⟩ = (⟨1493629,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9187_0_0j0
  · exact n9187_0_0j1
  · exact n9187_0_0j2
  · exact n9187_0_0j3
  · exact n9187_0_0j4
  · exact n9187_0_0j5
  · exact n9187_0_0j6
  · exact n9187_0_0j7
  · exact n9187_0_0j8
  · exact n9187_0_0j9
  · exact n9187_0_0j10
private theorem n9188_0_0j0 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9188_0_0v (by simp) n9188_0_0t0
private theorem n9188_0_0j1 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9188_0_0v (by simp) n9188_0_0t1
private theorem n9188_0_0j2 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9188_0_0v (by simp) n9188_0_0t2
private theorem n9188_0_0j3 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9188_0_0v (by simp) n9188_0_0t3
private theorem n9188_0_0j5 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9188_0_0v (by simp) n9188_0_0t5
private theorem n9188_0_0j6 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9188_0_0v (fun _ => activeSpan135) n9188_0_0t6
private theorem n9188_0_0j7 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9188_0_0v (by simp) n9188_0_0t7
private theorem n9188_0_0j8 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9188_0_0v (by simp) n9188_0_0t8
private theorem n9188_0_0j9 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9188_0_0v (by simp) n9188_0_0t9
private theorem n9188_0_0j4 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9188_valid endpointValue9189_valid endpointPass9188_4
private theorem n9188_0_0j10 : SpanFeatureComponent (atomOwner ⟨9188,by decide⟩) 135 (⟨1493629,2211840,by decide,by decide⟩ : ℚ) (⟨141620213,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9188_valid endpointValue9189_valid endpointPass9188_10
theorem atomReplay9188 : Numerics.SpanFeatureBounds (atomOwner ⟨9188,by decide⟩) (atomSpan ⟨9188,by decide⟩) (atomLeft ⟨9188,by decide⟩) (atomRight ⟨9188,by decide⟩) := by
  have hs : atomSpan ⟨9188,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9188,by decide⟩ = (⟨1493629,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9188,by decide⟩ = (⟨141620213,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9188_0_0j0
  · exact n9188_0_0j1
  · exact n9188_0_0j2
  · exact n9188_0_0j3
  · exact n9188_0_0j4
  · exact n9188_0_0j5
  · exact n9188_0_0j6
  · exact n9188_0_0j7
  · exact n9188_0_0j8
  · exact n9188_0_0j9
  · exact n9188_0_0j10
private theorem n9189_0_0j0 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9189_0_0v (by simp) n9189_0_0t0
private theorem n9189_0_0j1 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9189_0_0v (by simp) n9189_0_0t1
private theorem n9189_0_0j2 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9189_0_0v (by simp) n9189_0_0t2
private theorem n9189_0_0j3 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9189_0_0v (by simp) n9189_0_0t3
private theorem n9189_0_0j5 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9189_0_0v (by simp) n9189_0_0t5
private theorem n9189_0_0j6 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9189_0_0v (fun _ => activeSpan135) n9189_0_0t6
private theorem n9189_0_0j7 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9189_0_0v (by simp) n9189_0_0t7
private theorem n9189_0_0j8 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9189_0_0v (by simp) n9189_0_0t8
private theorem n9189_0_0j9 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9189_0_0v (by simp) n9189_0_0t9
private theorem n9189_0_0j4 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9189_valid endpointValue9190_valid endpointPass9189_4
private theorem n9189_0_0j10 : SpanFeatureComponent (atomOwner ⟨9189,by decide⟩) 135 (⟨141620213,209715200,by decide,by decide⟩ : ℚ) (⟨477975259,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9189_valid endpointValue9190_valid endpointPass9189_10
theorem atomReplay9189 : Numerics.SpanFeatureBounds (atomOwner ⟨9189,by decide⟩) (atomSpan ⟨9189,by decide⟩) (atomLeft ⟨9189,by decide⟩) (atomRight ⟨9189,by decide⟩) := by
  have hs : atomSpan ⟨9189,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9189,by decide⟩ = (⟨141620213,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9189,by decide⟩ = (⟨477975259,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9189_0_0j0
  · exact n9189_0_0j1
  · exact n9189_0_0j2
  · exact n9189_0_0j3
  · exact n9189_0_0j4
  · exact n9189_0_0j5
  · exact n9189_0_0j6
  · exact n9189_0_0j7
  · exact n9189_0_0j8
  · exact n9189_0_0j9
  · exact n9189_0_0j10
private theorem n9190_0_0j0 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9190_0_0v (by simp) n9190_0_0t0
private theorem n9190_0_0j1 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9190_0_0v (by simp) n9190_0_0t1
private theorem n9190_0_0j2 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9190_0_0v (by simp) n9190_0_0t2
private theorem n9190_0_0j3 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9190_0_0v (by simp) n9190_0_0t3
private theorem n9190_0_0j5 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9190_0_0v (by simp) n9190_0_0t5
private theorem n9190_0_0j6 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9190_0_0v (fun _ => activeSpan135) n9190_0_0t6
private theorem n9190_0_0j7 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9190_0_0v (by simp) n9190_0_0t7
private theorem n9190_0_0j8 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9190_0_0v (by simp) n9190_0_0t8
private theorem n9190_0_0j9 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9190_0_0v (by simp) n9190_0_0t9
private theorem n9190_0_0j4 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9190_valid endpointValue9191_valid endpointPass9190_4
private theorem n9190_0_0j10 : SpanFeatureComponent (atomOwner ⟨9190,by decide⟩) 135 (⟨477975259,707788800,by decide,by decide⟩ : ℚ) (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9190_valid endpointValue9191_valid endpointPass9190_10
theorem atomReplay9190 : Numerics.SpanFeatureBounds (atomOwner ⟨9190,by decide⟩) (atomSpan ⟨9190,by decide⟩) (atomLeft ⟨9190,by decide⟩) (atomRight ⟨9190,by decide⟩) := by
  have hs : atomSpan ⟨9190,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9190,by decide⟩ = (⟨477975259,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9190,by decide⟩ = (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9190_0_0j0
  · exact n9190_0_0j1
  · exact n9190_0_0j2
  · exact n9190_0_0j3
  · exact n9190_0_0j4
  · exact n9190_0_0j5
  · exact n9190_0_0j6
  · exact n9190_0_0j7
  · exact n9190_0_0j8
  · exact n9190_0_0j9
  · exact n9190_0_0j10
private theorem n9191_0_0j0 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9191_0_0v (by simp) n9191_0_0t0
private theorem n9191_0_0j1 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9191_0_0v (by simp) n9191_0_0t1
private theorem n9191_0_0j2 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9191_0_0v (by simp) n9191_0_0t2
private theorem n9191_0_0j3 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9191_0_0v (by simp) n9191_0_0t3
private theorem n9191_0_0j5 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9191_0_0v (by simp) n9191_0_0t5
private theorem n9191_0_0j6 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9191_0_0v (fun _ => activeSpan135) n9191_0_0t6
private theorem n9191_0_0j7 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9191_0_0v (by simp) n9191_0_0t7
private theorem n9191_0_0j8 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9191_0_0v (by simp) n9191_0_0t8
private theorem n9191_0_0j9 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9191_0_0v (by simp) n9191_0_0t9
private theorem n9191_0_0j4 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9191_valid endpointValue9192_valid endpointPass9191_4
private theorem n9191_0_0j10 : SpanFeatureComponent (atomOwner ⟨9191,by decide⟩) 135 (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) (⟨442583,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9191_valid endpointValue9192_valid endpointPass9191_10
theorem atomReplay9191 : Numerics.SpanFeatureBounds (atomOwner ⟨9191,by decide⟩) (atomSpan ⟨9191,by decide⟩) (atomLeft ⟨9191,by decide⟩) (atomRight ⟨9191,by decide⟩) := by
  have hs : atomSpan ⟨9191,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9191,by decide⟩ = (⟨3823859197,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9191,by decide⟩ = (⟨442583,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9191_0_0j0
  · exact n9191_0_0j1
  · exact n9191_0_0j2
  · exact n9191_0_0j3
  · exact n9191_0_0j4
  · exact n9191_0_0j5
  · exact n9191_0_0j6
  · exact n9191_0_0j7
  · exact n9191_0_0j8
  · exact n9191_0_0j9
  · exact n9191_0_0j10
private theorem n9192_0_0j0 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9192_0_0v (by simp) n9192_0_0t0
private theorem n9192_0_0j1 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9192_0_0v (by simp) n9192_0_0t1
private theorem n9192_0_0j2 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9192_0_0v (by simp) n9192_0_0t2
private theorem n9192_0_0j3 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9192_0_0v (by simp) n9192_0_0t3
private theorem n9192_0_0j5 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9192_0_0v (by simp) n9192_0_0t5
private theorem n9192_0_0j6 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9192_0_0v (fun _ => activeSpan135) n9192_0_0t6
private theorem n9192_0_0j7 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9192_0_0v (by simp) n9192_0_0t7
private theorem n9192_0_0j8 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9192_0_0v (by simp) n9192_0_0t8
private theorem n9192_0_0j9 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9192_0_0v (by simp) n9192_0_0t9
private theorem n9192_0_0j4 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9192_valid endpointValue9193_valid endpointPass9192_4
private theorem n9192_0_0j10 : SpanFeatureComponent (atomOwner ⟨9192,by decide⟩) 135 (⟨442583,655360,by decide,by decide⟩ : ℚ) (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9192_valid endpointValue9193_valid endpointPass9192_10
theorem atomReplay9192 : Numerics.SpanFeatureBounds (atomOwner ⟨9192,by decide⟩) (atomSpan ⟨9192,by decide⟩) (atomLeft ⟨9192,by decide⟩) (atomRight ⟨9192,by decide⟩) := by
  have hs : atomSpan ⟨9192,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9192,by decide⟩ = (⟨442583,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9192,by decide⟩ = (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9192_0_0j0
  · exact n9192_0_0j1
  · exact n9192_0_0j2
  · exact n9192_0_0j3
  · exact n9192_0_0j4
  · exact n9192_0_0j5
  · exact n9192_0_0j6
  · exact n9192_0_0j7
  · exact n9192_0_0j8
  · exact n9192_0_0j9
  · exact n9192_0_0j10
private theorem n9193_0_0j0 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9193_0_0v (by simp) n9193_0_0t0
private theorem n9193_0_0j1 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9193_0_0v (by simp) n9193_0_0t1
private theorem n9193_0_0j2 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9193_0_0v (by simp) n9193_0_0t2
private theorem n9193_0_0j3 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9193_0_0v (by simp) n9193_0_0t3
private theorem n9193_0_0j5 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9193_0_0v (by simp) n9193_0_0t5
private theorem n9193_0_0j6 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9193_0_0v (fun _ => activeSpan135) n9193_0_0t6
private theorem n9193_0_0j7 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9193_0_0v (by simp) n9193_0_0t7
private theorem n9193_0_0j8 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9193_0_0v (by simp) n9193_0_0t8
private theorem n9193_0_0j9 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9193_0_0v (by simp) n9193_0_0t9
private theorem n9193_0_0j4 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9193_valid endpointValue9194_valid endpointPass9193_4
private theorem n9193_0_0j10 : SpanFeatureComponent (atomOwner ⟨9193,by decide⟩) 135 (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) (⟨478004417,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9193_valid endpointValue9194_valid endpointPass9193_10
theorem atomReplay9193 : Numerics.SpanFeatureBounds (atomOwner ⟨9193,by decide⟩) (atomSpan ⟨9193,by decide⟩) (atomLeft ⟨9193,by decide⟩) (atomRight ⟨9193,by decide⟩) := by
  have hs : atomSpan ⟨9193,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9193,by decide⟩ = (⟨764795167,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9193,by decide⟩ = (⟨478004417,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9193_0_0j0
  · exact n9193_0_0j1
  · exact n9193_0_0j2
  · exact n9193_0_0j3
  · exact n9193_0_0j4
  · exact n9193_0_0j5
  · exact n9193_0_0j6
  · exact n9193_0_0j7
  · exact n9193_0_0j8
  · exact n9193_0_0j9
  · exact n9193_0_0j10
private theorem n9194_0_0j0 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9194_0_0v (by simp) n9194_0_0t0
private theorem n9194_0_0j1 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9194_0_0v (by simp) n9194_0_0t1
private theorem n9194_0_0j2 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9194_0_0v (by simp) n9194_0_0t2
private theorem n9194_0_0j3 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9194_0_0v (by simp) n9194_0_0t3
private theorem n9194_0_0j5 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9194_0_0v (by simp) n9194_0_0t5
private theorem n9194_0_0j6 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9194_0_0v (fun _ => activeSpan135) n9194_0_0t6
private theorem n9194_0_0j7 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9194_0_0v (by simp) n9194_0_0t7
private theorem n9194_0_0j8 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9194_0_0v (by simp) n9194_0_0t8
private theorem n9194_0_0j9 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9194_0_0v (by simp) n9194_0_0t9
private theorem n9194_0_0j4 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9194_valid endpointValue9195_valid endpointPass9194_4
private theorem n9194_0_0j10 : SpanFeatureComponent (atomOwner ⟨9194,by decide⟩) 135 (⟨478004417,707788800,by decide,by decide⟩ : ℚ) (⟨141633171,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9194_valid endpointValue9195_valid endpointPass9194_10
theorem atomReplay9194 : Numerics.SpanFeatureBounds (atomOwner ⟨9194,by decide⟩) (atomSpan ⟨9194,by decide⟩) (atomLeft ⟨9194,by decide⟩) (atomRight ⟨9194,by decide⟩) := by
  have hs : atomSpan ⟨9194,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9194,by decide⟩ = (⟨478004417,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9194,by decide⟩ = (⟨141633171,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9194_0_0j0
  · exact n9194_0_0j1
  · exact n9194_0_0j2
  · exact n9194_0_0j3
  · exact n9194_0_0j4
  · exact n9194_0_0j5
  · exact n9194_0_0j6
  · exact n9194_0_0j7
  · exact n9194_0_0j8
  · exact n9194_0_0j9
  · exact n9194_0_0j10
private theorem n9195_0_0j0 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9195_0_0v (by simp) n9195_0_0t0
private theorem n9195_0_0j1 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9195_0_0v (by simp) n9195_0_0t1
private theorem n9195_0_0j2 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9195_0_0v (by simp) n9195_0_0t2
private theorem n9195_0_0j3 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9195_0_0v (by simp) n9195_0_0t3
private theorem n9195_0_0j5 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9195_0_0v (by simp) n9195_0_0t5
private theorem n9195_0_0j6 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9195_0_0v (fun _ => activeSpan135) n9195_0_0t6
private theorem n9195_0_0j7 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9195_0_0v (by simp) n9195_0_0t7
private theorem n9195_0_0j8 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9195_0_0v (by simp) n9195_0_0t8
private theorem n9195_0_0j9 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9195_0_0v (by simp) n9195_0_0t9
private theorem n9195_0_0j4 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9195_valid endpointValue9196_valid endpointPass9195_4
private theorem n9195_0_0j10 : SpanFeatureComponent (atomOwner ⟨9195,by decide⟩) 135 (⟨141633171,209715200,by decide,by decide⟩ : ℚ) (⟨3647,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9195_valid endpointValue9196_valid endpointPass9195_10
theorem atomReplay9195 : Numerics.SpanFeatureBounds (atomOwner ⟨9195,by decide⟩) (atomSpan ⟨9195,by decide⟩) (atomLeft ⟨9195,by decide⟩) (atomRight ⟨9195,by decide⟩) := by
  have hs : atomSpan ⟨9195,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9195,by decide⟩ = (⟨141633171,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9195,by decide⟩ = (⟨3647,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9195_0_0j0
  · exact n9195_0_0j1
  · exact n9195_0_0j2
  · exact n9195_0_0j3
  · exact n9195_0_0j4
  · exact n9195_0_0j5
  · exact n9195_0_0j6
  · exact n9195_0_0j7
  · exact n9195_0_0j8
  · exact n9195_0_0j9
  · exact n9195_0_0j10
private theorem n9196_0_0j0 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9196_0_0v (by simp) n9196_0_0t0
private theorem n9196_0_0j1 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9196_0_0v (by simp) n9196_0_0t1
private theorem n9196_0_0j2 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9196_0_0v (by simp) n9196_0_0t2
private theorem n9196_0_0j3 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9196_0_0v (by simp) n9196_0_0t3
private theorem n9196_0_0j5 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9196_0_0v (by simp) n9196_0_0t5
private theorem n9196_0_0j6 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9196_0_0v (fun _ => activeSpan135) n9196_0_0t6
private theorem n9196_0_0j7 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9196_0_0v (by simp) n9196_0_0t7
private theorem n9196_0_0j8 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9196_0_0v (by simp) n9196_0_0t8
private theorem n9196_0_0j9 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9196_0_0v (by simp) n9196_0_0t9
private theorem n9196_0_0j4 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9196_valid endpointValue9197_valid endpointPass9196_4
private theorem n9196_0_0j10 : SpanFeatureComponent (atomOwner ⟨9196,by decide⟩) 135 (⟨3647,5400,by decide,by decide⟩ : ℚ) (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9196_valid endpointValue9197_valid endpointPass9196_10
theorem atomReplay9196 : Numerics.SpanFeatureBounds (atomOwner ⟨9196,by decide⟩) (atomSpan ⟨9196,by decide⟩) (atomLeft ⟨9196,by decide⟩) (atomRight ⟨9196,by decide⟩) := by
  have hs : atomSpan ⟨9196,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9196,by decide⟩ = (⟨3647,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9196,by decide⟩ = (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9196_0_0j0
  · exact n9196_0_0j1
  · exact n9196_0_0j2
  · exact n9196_0_0j3
  · exact n9196_0_0j4
  · exact n9196_0_0j5
  · exact n9196_0_0j6
  · exact n9196_0_0j7
  · exact n9196_0_0j8
  · exact n9196_0_0j9
  · exact n9196_0_0j10
private theorem n9197_0_0j0 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9197_0_0v (by simp) n9197_0_0t0
private theorem n9197_0_0j1 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9197_0_0v (by simp) n9197_0_0t1
private theorem n9197_0_0j2 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9197_0_0v (by simp) n9197_0_0t2
private theorem n9197_0_0j3 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9197_0_0v (by simp) n9197_0_0t3
private theorem n9197_0_0j5 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9197_0_0v (by simp) n9197_0_0t5
private theorem n9197_0_0j6 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9197_0_0v (fun _ => activeSpan135) n9197_0_0t6
private theorem n9197_0_0j7 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9197_0_0v (by simp) n9197_0_0t7
private theorem n9197_0_0j8 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9197_0_0v (by simp) n9197_0_0t8
private theorem n9197_0_0j9 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9197_0_0v (by simp) n9197_0_0t9
private theorem n9197_0_0j4 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9197_valid endpointValue9198_valid endpointPass9197_4
private theorem n9197_0_0j10 : SpanFeatureComponent (atomOwner ⟨9197,by decide⟩) 135 (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) (⟨3541001,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9197_valid endpointValue9198_valid endpointPass9197_10
theorem atomReplay9197 : Numerics.SpanFeatureBounds (atomOwner ⟨9197,by decide⟩) (atomSpan ⟨9197,by decide⟩) (atomLeft ⟨9197,by decide⟩) (atomRight ⟨9197,by decide⟩) := by
  have hs : atomSpan ⟨9197,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9197,by decide⟩ = (⟨764843699,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9197,by decide⟩ = (⟨3541001,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9197_0_0j0
  · exact n9197_0_0j1
  · exact n9197_0_0j2
  · exact n9197_0_0j3
  · exact n9197_0_0j4
  · exact n9197_0_0j5
  · exact n9197_0_0j6
  · exact n9197_0_0j7
  · exact n9197_0_0j8
  · exact n9197_0_0j9
  · exact n9197_0_0j10
private theorem n9198_0_0j0 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9198_0_0v (by simp) n9198_0_0t0
private theorem n9198_0_0j1 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9198_0_0v (by simp) n9198_0_0t1
private theorem n9198_0_0j2 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9198_0_0v (by simp) n9198_0_0t2
private theorem n9198_0_0j3 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9198_0_0v (by simp) n9198_0_0t3
private theorem n9198_0_0j5 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9198_0_0v (by simp) n9198_0_0t5
private theorem n9198_0_0j6 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9198_0_0v (fun _ => activeSpan135) n9198_0_0t6
private theorem n9198_0_0j7 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9198_0_0v (by simp) n9198_0_0t7
private theorem n9198_0_0j8 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9198_0_0v (by simp) n9198_0_0t8
private theorem n9198_0_0j9 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9198_0_0v (by simp) n9198_0_0t9
private theorem n9198_0_0j4 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9198_valid endpointValue9199_valid endpointPass9198_4
private theorem n9198_0_0j10 : SpanFeatureComponent (atomOwner ⟨9198,by decide⟩) 135 (⟨3541001,5242880,by decide,by decide⟩ : ℚ) (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9198_valid endpointValue9199_valid endpointPass9198_10
theorem atomReplay9198 : Numerics.SpanFeatureBounds (atomOwner ⟨9198,by decide⟩) (atomSpan ⟨9198,by decide⟩) (atomLeft ⟨9198,by decide⟩) (atomRight ⟨9198,by decide⟩) := by
  have hs : atomSpan ⟨9198,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9198,by decide⟩ = (⟨3541001,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9198,by decide⟩ = (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9198_0_0j0
  · exact n9198_0_0j1
  · exact n9198_0_0j2
  · exact n9198_0_0j3
  · exact n9198_0_0j4
  · exact n9198_0_0j5
  · exact n9198_0_0j6
  · exact n9198_0_0j7
  · exact n9198_0_0j8
  · exact n9198_0_0j9
  · exact n9198_0_0j10
private theorem n9199_0_0j0 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9199_0_0v (by simp) n9199_0_0t0
private theorem n9199_0_0j1 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9199_0_0v (by simp) n9199_0_0t1
private theorem n9199_0_0j2 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9199_0_0v (by simp) n9199_0_0t2
private theorem n9199_0_0j3 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9199_0_0v (by simp) n9199_0_0t3
private theorem n9199_0_0j5 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9199_0_0v (by simp) n9199_0_0t5
private theorem n9199_0_0j6 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9199_0_0v (fun _ => activeSpan135) n9199_0_0t6
private theorem n9199_0_0j7 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9199_0_0v (by simp) n9199_0_0t7
private theorem n9199_0_0j8 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9199_0_0v (by simp) n9199_0_0t8
private theorem n9199_0_0j9 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9199_0_0v (by simp) n9199_0_0t9
private theorem n9199_0_0j4 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9199_valid endpointValue9200_valid endpointPass9199_4
private theorem n9199_0_0j10 : SpanFeatureComponent (atomOwner ⟨9199,by decide⟩) 135 (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) (⟨59756383,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9199_valid endpointValue9200_valid endpointPass9199_10
theorem atomReplay9199 : Numerics.SpanFeatureBounds (atomOwner ⟨9199,by decide⟩) (atomSpan ⟨9199,by decide⟩) (atomLeft ⟨9199,by decide⟩) (atomRight ⟨9199,by decide⟩) := by
  have hs : atomSpan ⟨9199,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9199,by decide⟩ = (⟨3824344421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9199,by decide⟩ = (⟨59756383,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9199_0_0j0
  · exact n9199_0_0j1
  · exact n9199_0_0j2
  · exact n9199_0_0j3
  · exact n9199_0_0j4
  · exact n9199_0_0j5
  · exact n9199_0_0j6
  · exact n9199_0_0j7
  · exact n9199_0_0j8
  · exact n9199_0_0j9
  · exact n9199_0_0j10
private theorem n9200_0_0j0 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9200_0_0v (by simp) n9200_0_0t0
private theorem n9200_0_0j1 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9200_0_0v (by simp) n9200_0_0t1
private theorem n9200_0_0j2 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9200_0_0v (by simp) n9200_0_0t2
private theorem n9200_0_0j3 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9200_0_0v (by simp) n9200_0_0t3
private theorem n9200_0_0j5 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9200_0_0v (by simp) n9200_0_0t5
private theorem n9200_0_0j6 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9200_0_0v (fun _ => activeSpan135) n9200_0_0t6
private theorem n9200_0_0j7 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9200_0_0v (by simp) n9200_0_0t7
private theorem n9200_0_0j8 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9200_0_0v (by simp) n9200_0_0t8
private theorem n9200_0_0j9 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9200_0_0v (by simp) n9200_0_0t9
private theorem n9200_0_0j4 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9200_valid endpointValue9201_valid endpointPass9200_4
private theorem n9200_0_0j10 : SpanFeatureComponent (atomOwner ⟨9200,by decide⟩) 135 (⟨59756383,88473600,by decide,by decide⟩ : ℚ) (⟨141647161,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9200_valid endpointValue9201_valid endpointPass9200_10
theorem atomReplay9200 : Numerics.SpanFeatureBounds (atomOwner ⟨9200,by decide⟩) (atomSpan ⟨9200,by decide⟩) (atomLeft ⟨9200,by decide⟩) (atomRight ⟨9200,by decide⟩) := by
  have hs : atomSpan ⟨9200,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9200,by decide⟩ = (⟨59756383,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9200,by decide⟩ = (⟨141647161,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9200_0_0j0
  · exact n9200_0_0j1
  · exact n9200_0_0j2
  · exact n9200_0_0j3
  · exact n9200_0_0j4
  · exact n9200_0_0j5
  · exact n9200_0_0j6
  · exact n9200_0_0j7
  · exact n9200_0_0j8
  · exact n9200_0_0j9
  · exact n9200_0_0j10
private theorem n9201_0_0j0 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9201_0_0v (by simp) n9201_0_0t0
private theorem n9201_0_0j1 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9201_0_0v (by simp) n9201_0_0t1
private theorem n9201_0_0j2 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9201_0_0v (by simp) n9201_0_0t2
private theorem n9201_0_0j3 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9201_0_0v (by simp) n9201_0_0t3
private theorem n9201_0_0j5 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9201_0_0v (by simp) n9201_0_0t5
private theorem n9201_0_0j6 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9201_0_0v (fun _ => activeSpan135) n9201_0_0t6
private theorem n9201_0_0j7 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9201_0_0v (by simp) n9201_0_0t7
private theorem n9201_0_0j8 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9201_0_0v (by simp) n9201_0_0t8
private theorem n9201_0_0j9 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9201_0_0v (by simp) n9201_0_0t9
private theorem n9201_0_0j4 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9201_valid endpointValue9202_valid endpointPass9201_4
private theorem n9201_0_0j10 : SpanFeatureComponent (atomOwner ⟨9201,by decide⟩) 135 (⟨141647161,209715200,by decide,by decide⟩ : ℚ) (⟨95613473,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9201_valid endpointValue9202_valid endpointPass9201_10
theorem atomReplay9201 : Numerics.SpanFeatureBounds (atomOwner ⟨9201,by decide⟩) (atomSpan ⟨9201,by decide⟩) (atomLeft ⟨9201,by decide⟩) (atomRight ⟨9201,by decide⟩) := by
  have hs : atomSpan ⟨9201,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9201,by decide⟩ = (⟨141647161,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9201,by decide⟩ = (⟨95613473,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9201_0_0j0
  · exact n9201_0_0j1
  · exact n9201_0_0j2
  · exact n9201_0_0j3
  · exact n9201_0_0j4
  · exact n9201_0_0j5
  · exact n9201_0_0j6
  · exact n9201_0_0j7
  · exact n9201_0_0j8
  · exact n9201_0_0j9
  · exact n9201_0_0j10
private theorem n9202_0_0j0 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9202_0_0v (by simp) n9202_0_0t0
private theorem n9202_0_0j1 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9202_0_0v (by simp) n9202_0_0t1
private theorem n9202_0_0j2 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9202_0_0v (by simp) n9202_0_0t2
private theorem n9202_0_0j3 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9202_0_0v (by simp) n9202_0_0t3
private theorem n9202_0_0j5 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9202_0_0v (by simp) n9202_0_0t5
private theorem n9202_0_0j6 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9202_0_0v (fun _ => activeSpan135) n9202_0_0t6
private theorem n9202_0_0j7 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9202_0_0v (by simp) n9202_0_0t7
private theorem n9202_0_0j8 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9202_0_0v (by simp) n9202_0_0t8
private theorem n9202_0_0j9 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9202_0_0v (by simp) n9202_0_0t9
private theorem n9202_0_0j4 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9202_valid endpointValue9203_valid endpointPass9202_4
private theorem n9202_0_0j10 : SpanFeatureComponent (atomOwner ⟨9202,by decide⟩) 135 (⟨95613473,141557760,by decide,by decide⟩ : ℚ) (⟨152984209,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9202_valid endpointValue9203_valid endpointPass9202_10
theorem atomReplay9202 : Numerics.SpanFeatureBounds (atomOwner ⟨9202,by decide⟩) (atomSpan ⟨9202,by decide⟩) (atomLeft ⟨9202,by decide⟩) (atomRight ⟨9202,by decide⟩) := by
  have hs : atomSpan ⟨9202,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9202,by decide⟩ = (⟨95613473,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9202,by decide⟩ = (⟨152984209,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9202_0_0j0
  · exact n9202_0_0j1
  · exact n9202_0_0j2
  · exact n9202_0_0j3
  · exact n9202_0_0j4
  · exact n9202_0_0j5
  · exact n9202_0_0j6
  · exact n9202_0_0j7
  · exact n9202_0_0j8
  · exact n9202_0_0j9
  · exact n9202_0_0j10
private theorem n9203_0_0j0 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9203_0_0v (by simp) n9203_0_0t0
private theorem n9203_0_0j1 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9203_0_0v (by simp) n9203_0_0t1
private theorem n9203_0_0j2 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9203_0_0v (by simp) n9203_0_0t2
private theorem n9203_0_0j3 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9203_0_0v (by simp) n9203_0_0t3
private theorem n9203_0_0j5 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9203_0_0v (by simp) n9203_0_0t5
private theorem n9203_0_0j6 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9203_0_0v (fun _ => activeSpan135) n9203_0_0t6
private theorem n9203_0_0j7 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9203_0_0v (by simp) n9203_0_0t7
private theorem n9203_0_0j8 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9203_0_0v (by simp) n9203_0_0t8
private theorem n9203_0_0j9 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9203_0_0v (by simp) n9203_0_0t9
private theorem n9203_0_0j4 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9203_valid endpointValue9204_valid endpointPass9203_4
private theorem n9203_0_0j10 : SpanFeatureComponent (atomOwner ⟨9203,by decide⟩) 135 (⟨152984209,226492416,by decide,by decide⟩ : ℚ) (⟨276669,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9203_valid endpointValue9204_valid endpointPass9203_10
theorem atomReplay9203 : Numerics.SpanFeatureBounds (atomOwner ⟨9203,by decide⟩) (atomSpan ⟨9203,by decide⟩) (atomLeft ⟨9203,by decide⟩) (atomRight ⟨9203,by decide⟩) := by
  have hs : atomSpan ⟨9203,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9203,by decide⟩ = (⟨152984209,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9203,by decide⟩ = (⟨276669,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9203_0_0j0
  · exact n9203_0_0j1
  · exact n9203_0_0j2
  · exact n9203_0_0j3
  · exact n9203_0_0j4
  · exact n9203_0_0j5
  · exact n9203_0_0j6
  · exact n9203_0_0j7
  · exact n9203_0_0j8
  · exact n9203_0_0j9
  · exact n9203_0_0j10
private theorem n9204_0_0j0 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9204_0_0v (by simp) n9204_0_0t0
private theorem n9204_0_0j1 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9204_0_0v (by simp) n9204_0_0t1
private theorem n9204_0_0j2 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9204_0_0v (by simp) n9204_0_0t2
private theorem n9204_0_0j3 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9204_0_0v (by simp) n9204_0_0t3
private theorem n9204_0_0j5 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9204_0_0v (by simp) n9204_0_0t5
private theorem n9204_0_0j6 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9204_0_0v (fun _ => activeSpan135) n9204_0_0t6
private theorem n9204_0_0j7 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9204_0_0v (by simp) n9204_0_0t7
private theorem n9204_0_0j8 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9204_0_0v (by simp) n9204_0_0t8
private theorem n9204_0_0j9 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9204_0_0v (by simp) n9204_0_0t9
private theorem n9204_0_0j4 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9204_valid endpointValue9205_valid endpointPass9204_4
private theorem n9204_0_0j10 : SpanFeatureComponent (atomOwner ⟨9204,by decide⟩) 135 (⟨276669,409600,by decide,by decide⟩ : ℚ) (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9204_valid endpointValue9205_valid endpointPass9204_10
theorem atomReplay9204 : Numerics.SpanFeatureBounds (atomOwner ⟨9204,by decide⟩) (atomSpan ⟨9204,by decide⟩) (atomLeft ⟨9204,by decide⟩) (atomRight ⟨9204,by decide⟩) := by
  have hs : atomSpan ⟨9204,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9204,by decide⟩ = (⟨276669,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9204,by decide⟩ = (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9204_0_0j0
  · exact n9204_0_0j1
  · exact n9204_0_0j2
  · exact n9204_0_0j3
  · exact n9204_0_0j4
  · exact n9204_0_0j5
  · exact n9204_0_0j6
  · exact n9204_0_0j7
  · exact n9204_0_0j8
  · exact n9204_0_0j9
  · exact n9204_0_0j10
private theorem n9205_0_0j0 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9205_0_0v (by simp) n9205_0_0t0
private theorem n9205_0_0j1 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9205_0_0v (by simp) n9205_0_0t1
private theorem n9205_0_0j2 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9205_0_0v (by simp) n9205_0_0t2
private theorem n9205_0_0j3 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9205_0_0v (by simp) n9205_0_0t3
private theorem n9205_0_0j5 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9205_0_0v (by simp) n9205_0_0t5
private theorem n9205_0_0j6 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9205_0_0v (fun _ => activeSpan135) n9205_0_0t6
private theorem n9205_0_0j7 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9205_0_0v (by simp) n9205_0_0t7
private theorem n9205_0_0j8 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9205_0_0v (by simp) n9205_0_0t8
private theorem n9205_0_0j9 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9205_0_0v (by simp) n9205_0_0t9
private theorem n9205_0_0j4 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9205_valid endpointValue9206_valid endpointPass9205_4
private theorem n9205_0_0j10 : SpanFeatureComponent (atomOwner ⟨9205,by decide⟩) 135 (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) (⟨478101059,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9205_valid endpointValue9206_valid endpointPass9205_10
theorem atomReplay9205 : Numerics.SpanFeatureBounds (atomOwner ⟨9205,by decide⟩) (atomSpan ⟨9205,by decide⟩) (atomLeft ⟨9205,by decide⟩) (atomRight ⟨9205,by decide⟩) := by
  have hs : atomSpan ⟨9205,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9205,by decide⟩ = (⟨3824740007,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9205,by decide⟩ = (⟨478101059,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9205_0_0j0
  · exact n9205_0_0j1
  · exact n9205_0_0j2
  · exact n9205_0_0j3
  · exact n9205_0_0j4
  · exact n9205_0_0j5
  · exact n9205_0_0j6
  · exact n9205_0_0j7
  · exact n9205_0_0j8
  · exact n9205_0_0j9
  · exact n9205_0_0j10
private theorem n9206_0_0j0 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9206_0_0v (by simp) n9206_0_0t0
private theorem n9206_0_0j1 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9206_0_0v (by simp) n9206_0_0t1
private theorem n9206_0_0j2 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9206_0_0v (by simp) n9206_0_0t2
private theorem n9206_0_0j3 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9206_0_0v (by simp) n9206_0_0t3
private theorem n9206_0_0j5 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9206_0_0v (by simp) n9206_0_0t5
private theorem n9206_0_0j6 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9206_0_0v (fun _ => activeSpan135) n9206_0_0t6
private theorem n9206_0_0j7 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9206_0_0v (by simp) n9206_0_0t7
private theorem n9206_0_0j8 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9206_0_0v (by simp) n9206_0_0t8
private theorem n9206_0_0j9 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9206_0_0v (by simp) n9206_0_0t9
private theorem n9206_0_0j4 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9206_valid endpointValue9207_valid endpointPass9206_4
private theorem n9206_0_0j10 : SpanFeatureComponent (atomOwner ⟨9206,by decide⟩) 135 (⟨478101059,707788800,by decide,by decide⟩ : ℚ) (⟨28332427,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9206_valid endpointValue9207_valid endpointPass9206_10
theorem atomReplay9206 : Numerics.SpanFeatureBounds (atomOwner ⟨9206,by decide⟩) (atomSpan ⟨9206,by decide⟩) (atomLeft ⟨9206,by decide⟩) (atomRight ⟨9206,by decide⟩) := by
  have hs : atomSpan ⟨9206,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9206,by decide⟩ = (⟨478101059,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9206,by decide⟩ = (⟨28332427,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9206_0_0j0
  · exact n9206_0_0j1
  · exact n9206_0_0j2
  · exact n9206_0_0j3
  · exact n9206_0_0j4
  · exact n9206_0_0j5
  · exact n9206_0_0j6
  · exact n9206_0_0j7
  · exact n9206_0_0j8
  · exact n9206_0_0j9
  · exact n9206_0_0j10
private theorem n9207_0_0j0 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9207_0_0v (by simp) n9207_0_0t0
private theorem n9207_0_0j1 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9207_0_0v (by simp) n9207_0_0t1
private theorem n9207_0_0j2 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9207_0_0v (by simp) n9207_0_0t2
private theorem n9207_0_0j3 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9207_0_0v (by simp) n9207_0_0t3
private theorem n9207_0_0j5 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9207_0_0v (by simp) n9207_0_0t5
private theorem n9207_0_0j6 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9207_0_0v (fun _ => activeSpan135) n9207_0_0t6
private theorem n9207_0_0j7 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9207_0_0v (by simp) n9207_0_0t7
private theorem n9207_0_0j8 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9207_0_0v (by simp) n9207_0_0t8
private theorem n9207_0_0j9 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9207_0_0v (by simp) n9207_0_0t9
private theorem n9207_0_0j4 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9207_valid endpointValue9208_valid endpointPass9207_4
private theorem n9207_0_0j10 : SpanFeatureComponent (atomOwner ⟨9207,by decide⟩) 135 (⟨28332427,41943040,by decide,by decide⟩ : ℚ) (⟨11952961,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9207_valid endpointValue9208_valid endpointPass9207_10
theorem atomReplay9207 : Numerics.SpanFeatureBounds (atomOwner ⟨9207,by decide⟩) (atomSpan ⟨9207,by decide⟩) (atomLeft ⟨9207,by decide⟩) (atomRight ⟨9207,by decide⟩) := by
  have hs : atomSpan ⟨9207,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9207,by decide⟩ = (⟨28332427,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9207,by decide⟩ = (⟨11952961,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9207_0_0j0
  · exact n9207_0_0j1
  · exact n9207_0_0j2
  · exact n9207_0_0j3
  · exact n9207_0_0j4
  · exact n9207_0_0j5
  · exact n9207_0_0j6
  · exact n9207_0_0j7
  · exact n9207_0_0j8
  · exact n9207_0_0j9
  · exact n9207_0_0j10
private theorem n9208_0_0j0 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9208_0_0v (by simp) n9208_0_0t0
private theorem n9208_0_0j1 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9208_0_0v (by simp) n9208_0_0t1
private theorem n9208_0_0j2 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9208_0_0v (by simp) n9208_0_0t2
private theorem n9208_0_0j3 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9208_0_0v (by simp) n9208_0_0t3
private theorem n9208_0_0j5 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9208_0_0v (by simp) n9208_0_0t5
private theorem n9208_0_0j6 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9208_0_0v (fun _ => activeSpan135) n9208_0_0t6
private theorem n9208_0_0j7 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9208_0_0v (by simp) n9208_0_0t7
private theorem n9208_0_0j8 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9208_0_0v (by simp) n9208_0_0t8
private theorem n9208_0_0j9 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9208_0_0v (by simp) n9208_0_0t9
private theorem n9208_0_0j4 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9208_valid endpointValue9209_valid endpointPass9208_4
private theorem n9208_0_0j10 : SpanFeatureComponent (atomOwner ⟨9208,by decide⟩) 135 (⟨11952961,17694720,by decide,by decide⟩ : ℚ) (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9208_valid endpointValue9209_valid endpointPass9208_10
theorem atomReplay9208 : Numerics.SpanFeatureBounds (atomOwner ⟨9208,by decide⟩) (atomSpan ⟨9208,by decide⟩) (atomLeft ⟨9208,by decide⟩) (atomRight ⟨9208,by decide⟩) := by
  have hs : atomSpan ⟨9208,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9208,by decide⟩ = (⟨11952961,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9208,by decide⟩ = (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9208_0_0j0
  · exact n9208_0_0j1
  · exact n9208_0_0j2
  · exact n9208_0_0j3
  · exact n9208_0_0j4
  · exact n9208_0_0j5
  · exact n9208_0_0j6
  · exact n9208_0_0j7
  · exact n9208_0_0j8
  · exact n9208_0_0j9
  · exact n9208_0_0j10
private theorem n9209_0_0j0 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9209_0_0v (by simp) n9209_0_0t0
private theorem n9209_0_0j1 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9209_0_0v (by simp) n9209_0_0t1
private theorem n9209_0_0j2 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9209_0_0v (by simp) n9209_0_0t2
private theorem n9209_0_0j3 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9209_0_0v (by simp) n9209_0_0t3
private theorem n9209_0_0j5 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9209_0_0v (by simp) n9209_0_0t5
private theorem n9209_0_0j6 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9209_0_0v (fun _ => activeSpan135) n9209_0_0t6
private theorem n9209_0_0j7 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9209_0_0v (by simp) n9209_0_0t7
private theorem n9209_0_0j8 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9209_0_0v (by simp) n9209_0_0t8
private theorem n9209_0_0j9 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9209_0_0v (by simp) n9209_0_0t9
private theorem n9209_0_0j4 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9209_valid endpointValue9210_valid endpointPass9209_4
private theorem n9209_0_0j10 : SpanFeatureComponent (atomOwner ⟨9209,by decide⟩) 135 (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) (⟨17708747,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9209_valid endpointValue9210_valid endpointPass9209_10
theorem atomReplay9209 : Numerics.SpanFeatureBounds (atomOwner ⟨9209,by decide⟩) (atomSpan ⟨9209,by decide⟩) (atomLeft ⟨9209,by decide⟩) (atomRight ⟨9209,by decide⟩) := by
  have hs : atomSpan ⟨9209,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9209,by decide⟩ = (⟨3825018091,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9209,by decide⟩ = (⟨17708747,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9209_0_0j0
  · exact n9209_0_0j1
  · exact n9209_0_0j2
  · exact n9209_0_0j3
  · exact n9209_0_0j4
  · exact n9209_0_0j5
  · exact n9209_0_0j6
  · exact n9209_0_0j7
  · exact n9209_0_0j8
  · exact n9209_0_0j9
  · exact n9209_0_0j10
private theorem n9210_0_0j0 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9210_0_0v (by simp) n9210_0_0t0
private theorem n9210_0_0j1 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9210_0_0v (by simp) n9210_0_0t1
private theorem n9210_0_0j2 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9210_0_0v (by simp) n9210_0_0t2
private theorem n9210_0_0j3 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9210_0_0v (by simp) n9210_0_0t3
private theorem n9210_0_0j5 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9210_0_0v (by simp) n9210_0_0t5
private theorem n9210_0_0j6 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9210_0_0v (fun _ => activeSpan135) n9210_0_0t6
private theorem n9210_0_0j7 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9210_0_0v (by simp) n9210_0_0t7
private theorem n9210_0_0j8 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9210_0_0v (by simp) n9210_0_0t8
private theorem n9210_0_0j9 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9210_0_0v (by simp) n9210_0_0t9
private theorem n9210_0_0j4 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9210_valid endpointValue9211_valid endpointPass9210_4
private theorem n9210_0_0j10 : SpanFeatureComponent (atomOwner ⟨9210,by decide⟩) 135 (⟨17708747,26214400,by decide,by decide⟩ : ℚ) (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9210_valid endpointValue9211_valid endpointPass9210_10
theorem atomReplay9210 : Numerics.SpanFeatureBounds (atomOwner ⟨9210,by decide⟩) (atomSpan ⟨9210,by decide⟩) (atomLeft ⟨9210,by decide⟩) (atomRight ⟨9210,by decide⟩) := by
  have hs : atomSpan ⟨9210,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9210,by decide⟩ = (⟨17708747,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9210,by decide⟩ = (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9210_0_0j0
  · exact n9210_0_0j1
  · exact n9210_0_0j2
  · exact n9210_0_0j3
  · exact n9210_0_0j4
  · exact n9210_0_0j5
  · exact n9210_0_0j6
  · exact n9210_0_0j7
  · exact n9210_0_0j8
  · exact n9210_0_0j9
  · exact n9210_0_0j10
private theorem n9211_0_0j0 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9211_0_0v (by simp) n9211_0_0t0
private theorem n9211_0_0j1 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9211_0_0v (by simp) n9211_0_0t1
private theorem n9211_0_0j2 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9211_0_0v (by simp) n9211_0_0t2
private theorem n9211_0_0j3 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9211_0_0v (by simp) n9211_0_0t3
private theorem n9211_0_0j5 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9211_0_0v (by simp) n9211_0_0t5
private theorem n9211_0_0j6 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9211_0_0v (fun _ => activeSpan135) n9211_0_0t6
private theorem n9211_0_0j7 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9211_0_0v (by simp) n9211_0_0t7
private theorem n9211_0_0j8 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9211_0_0v (by simp) n9211_0_0t8
private theorem n9211_0_0j9 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9211_0_0v (by simp) n9211_0_0t9
private theorem n9211_0_0j4 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9211_valid endpointValue9212_valid endpointPass9211_4
private theorem n9211_0_0j10 : SpanFeatureComponent (atomOwner ⟨9211,by decide⟩) 135 (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) (⟨186779,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9211_valid endpointValue9212_valid endpointPass9211_10
theorem atomReplay9211 : Numerics.SpanFeatureBounds (atomOwner ⟨9211,by decide⟩) (atomSpan ⟨9211,by decide⟩) (atomLeft ⟨9211,by decide⟩) (atomRight ⟨9211,by decide⟩) := by
  have hs : atomSpan ⟨9211,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9211,by decide⟩ = (⟨3825161297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9211,by decide⟩ = (⟨186779,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9211_0_0j0
  · exact n9211_0_0j1
  · exact n9211_0_0j2
  · exact n9211_0_0j3
  · exact n9211_0_0j4
  · exact n9211_0_0j5
  · exact n9211_0_0j6
  · exact n9211_0_0j7
  · exact n9211_0_0j8
  · exact n9211_0_0j9
  · exact n9211_0_0j10
private theorem n9212_0_0j0 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9212_0_0v (by simp) n9212_0_0t0
private theorem n9212_0_0j1 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9212_0_0v (by simp) n9212_0_0t1
private theorem n9212_0_0j2 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9212_0_0v (by simp) n9212_0_0t2
private theorem n9212_0_0j3 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9212_0_0v (by simp) n9212_0_0t3
private theorem n9212_0_0j5 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9212_0_0v (by simp) n9212_0_0t5
private theorem n9212_0_0j6 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9212_0_0v (fun _ => activeSpan135) n9212_0_0t6
private theorem n9212_0_0j7 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9212_0_0v (by simp) n9212_0_0t7
private theorem n9212_0_0j8 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9212_0_0v (by simp) n9212_0_0t8
private theorem n9212_0_0j9 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9212_0_0v (by simp) n9212_0_0t9
private theorem n9212_0_0j4 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9212_valid endpointValue9213_valid endpointPass9212_4
private theorem n9212_0_0j10 : SpanFeatureComponent (atomOwner ⟨9212,by decide⟩) 135 (⟨186779,276480,by decide,by decide⟩ : ℚ) (⟨28335609,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9212_valid endpointValue9213_valid endpointPass9212_10
theorem atomReplay9212 : Numerics.SpanFeatureBounds (atomOwner ⟨9212,by decide⟩) (atomSpan ⟨9212,by decide⟩) (atomLeft ⟨9212,by decide⟩) (atomRight ⟨9212,by decide⟩) := by
  have hs : atomSpan ⟨9212,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9212,by decide⟩ = (⟨186779,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9212,by decide⟩ = (⟨28335609,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9212_0_0j0
  · exact n9212_0_0j1
  · exact n9212_0_0j2
  · exact n9212_0_0j3
  · exact n9212_0_0j4
  · exact n9212_0_0j5
  · exact n9212_0_0j6
  · exact n9212_0_0j7
  · exact n9212_0_0j8
  · exact n9212_0_0j9
  · exact n9212_0_0j10
private theorem n9213_0_0j0 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9213_0_0v (by simp) n9213_0_0t0
private theorem n9213_0_0j1 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9213_0_0v (by simp) n9213_0_0t1
private theorem n9213_0_0j2 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9213_0_0v (by simp) n9213_0_0t2
private theorem n9213_0_0j3 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9213_0_0v (by simp) n9213_0_0t3
private theorem n9213_0_0j5 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9213_0_0v (by simp) n9213_0_0t5
private theorem n9213_0_0j6 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9213_0_0v (fun _ => activeSpan135) n9213_0_0t6
private theorem n9213_0_0j7 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9213_0_0v (by simp) n9213_0_0t7
private theorem n9213_0_0j8 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9213_0_0v (by simp) n9213_0_0t8
private theorem n9213_0_0j9 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9213_0_0v (by simp) n9213_0_0t9
private theorem n9213_0_0j4 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9213_valid endpointValue9214_valid endpointPass9213_4
private theorem n9213_0_0j10 : SpanFeatureComponent (atomOwner ⟨9213,by decide⟩) 135 (⟨28335609,41943040,by decide,by decide⟩ : ℚ) (⟨478172647,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9213_valid endpointValue9214_valid endpointPass9213_10
theorem atomReplay9213 : Numerics.SpanFeatureBounds (atomOwner ⟨9213,by decide⟩) (atomSpan ⟨9213,by decide⟩) (atomLeft ⟨9213,by decide⟩) (atomRight ⟨9213,by decide⟩) := by
  have hs : atomSpan ⟨9213,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9213,by decide⟩ = (⟨28335609,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9213,by decide⟩ = (⟨478172647,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9213_0_0j0
  · exact n9213_0_0j1
  · exact n9213_0_0j2
  · exact n9213_0_0j3
  · exact n9213_0_0j4
  · exact n9213_0_0j5
  · exact n9213_0_0j6
  · exact n9213_0_0j7
  · exact n9213_0_0j8
  · exact n9213_0_0j9
  · exact n9213_0_0j10
private theorem n9214_0_0j0 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9214_0_0v (by simp) n9214_0_0t0
private theorem n9214_0_0j1 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9214_0_0v (by simp) n9214_0_0t1
private theorem n9214_0_0j2 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9214_0_0v (by simp) n9214_0_0t2
private theorem n9214_0_0j3 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9214_0_0v (by simp) n9214_0_0t3
private theorem n9214_0_0j5 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9214_0_0v (by simp) n9214_0_0t5
private theorem n9214_0_0j6 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9214_0_0v (fun _ => activeSpan135) n9214_0_0t6
private theorem n9214_0_0j7 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9214_0_0v (by simp) n9214_0_0t7
private theorem n9214_0_0j8 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9214_0_0v (by simp) n9214_0_0t8
private theorem n9214_0_0j9 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9214_0_0v (by simp) n9214_0_0t9
private theorem n9214_0_0j4 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9214_valid endpointValue9215_valid endpointPass9214_4
private theorem n9214_0_0j10 : SpanFeatureComponent (atomOwner ⟨9214,by decide⟩) 135 (⟨478172647,707788800,by decide,by decide⟩ : ℚ) (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9214_valid endpointValue9215_valid endpointPass9214_10
theorem atomReplay9214 : Numerics.SpanFeatureBounds (atomOwner ⟨9214,by decide⟩) (atomSpan ⟨9214,by decide⟩) (atomLeft ⟨9214,by decide⟩) (atomRight ⟨9214,by decide⟩) := by
  have hs : atomSpan ⟨9214,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9214,by decide⟩ = (⟨478172647,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9214,by decide⟩ = (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9214_0_0j0
  · exact n9214_0_0j1
  · exact n9214_0_0j2
  · exact n9214_0_0j3
  · exact n9214_0_0j4
  · exact n9214_0_0j5
  · exact n9214_0_0j6
  · exact n9214_0_0j7
  · exact n9214_0_0j8
  · exact n9214_0_0j9
  · exact n9214_0_0j10
private theorem n9215_0_0j0 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9215_0_0v (by simp) n9215_0_0t0
private theorem n9215_0_0j1 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9215_0_0v (by simp) n9215_0_0t1
private theorem n9215_0_0j2 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9215_0_0v (by simp) n9215_0_0t2
private theorem n9215_0_0j3 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9215_0_0v (by simp) n9215_0_0t3
private theorem n9215_0_0j5 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9215_0_0v (by simp) n9215_0_0t5
private theorem n9215_0_0j6 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9215_0_0v (fun _ => activeSpan135) n9215_0_0t6
private theorem n9215_0_0j7 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9215_0_0v (by simp) n9215_0_0t7
private theorem n9215_0_0j8 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9215_0_0v (by simp) n9215_0_0t8
private theorem n9215_0_0j9 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9215_0_0v (by simp) n9215_0_0t9
private theorem n9215_0_0j4 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9215_valid endpointValue9216_valid endpointPass9215_4
private theorem n9215_0_0j10 : SpanFeatureComponent (atomOwner ⟨9215,by decide⟩) 135 (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) (⟨2213849,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9215_valid endpointValue9216_valid endpointPass9215_10
theorem atomReplay9215 : Numerics.SpanFeatureBounds (atomOwner ⟨9215,by decide⟩) (atomSpan ⟨9215,by decide⟩) (atomLeft ⟨9215,by decide⟩) (atomRight ⟨9215,by decide⟩) := by
  have hs : atomSpan ⟨9215,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9215,by decide⟩ = (⟨3825455797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9215,by decide⟩ = (⟨2213849,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9215_0_0j0
  · exact n9215_0_0j1
  · exact n9215_0_0j2
  · exact n9215_0_0j3
  · exact n9215_0_0j4
  · exact n9215_0_0j5
  · exact n9215_0_0j6
  · exact n9215_0_0j7
  · exact n9215_0_0j8
  · exact n9215_0_0j9
  · exact n9215_0_0j10

theorem replayPart287 : CoversIndices AtomReplayed 9184 9216 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9184 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9184
  · intro h
    exact atomReplay9185
  · intro h
    exact atomReplay9186
  · intro h
    exact atomReplay9187
  · intro h
    exact atomReplay9188
  · intro h
    exact atomReplay9189
  · intro h
    exact atomReplay9190
  · intro h
    exact atomReplay9191
  · intro h
    exact atomReplay9192
  · intro h
    exact atomReplay9193
  · intro h
    exact atomReplay9194
  · intro h
    exact atomReplay9195
  · intro h
    exact atomReplay9196
  · intro h
    exact atomReplay9197
  · intro h
    exact atomReplay9198
  · intro h
    exact atomReplay9199
  · intro h
    exact atomReplay9200
  · intro h
    exact atomReplay9201
  · intro h
    exact atomReplay9202
  · intro h
    exact atomReplay9203
  · intro h
    exact atomReplay9204
  · intro h
    exact atomReplay9205
  · intro h
    exact atomReplay9206
  · intro h
    exact atomReplay9207
  · intro h
    exact atomReplay9208
  · intro h
    exact atomReplay9209
  · intro h
    exact atomReplay9210
  · intro h
    exact atomReplay9211
  · intro h
    exact atomReplay9212
  · intro h
    exact atomReplay9213
  · intro h
    exact atomReplay9214
  · intro h
    exact atomReplay9215
end Frankl.CertificateFeature
