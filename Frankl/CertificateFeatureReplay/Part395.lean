import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part395
import Frankl.CertificateFeatureReplay.Part393
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12640_0_0j0 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12640_0_0v (by simp) n12640_0_0t0
private theorem n12640_0_0j1 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12640_0_0v (by simp) n12640_0_0t1
private theorem n12640_0_0j2 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12640_0_0v (by simp) n12640_0_0t2
private theorem n12640_0_0j3 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12640_0_0v (by simp) n12640_0_0t3
private theorem n12640_0_0j5 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12640_0_0v (by simp) n12640_0_0t5
private theorem n12640_0_0j6 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12640_0_0v (fun _ => activeSpan142) n12640_0_0t6
private theorem n12640_0_0j7 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12640_0_0v (by simp) n12640_0_0t7
private theorem n12640_0_0j8 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12640_0_0v (by simp) n12640_0_0t8
private theorem n12640_0_0j9 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12640_0_0v (by simp) n12640_0_0t9
private theorem n12640_0_0j4 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12640_valid endpointValue12641_valid endpointPass12640_4
private theorem n12640_0_0j10 : SpanFeatureComponent (atomOwner ⟨12640,by decide⟩) 142 (⟨63044351,88473600,by decide,by decide⟩ : ℚ) (⟨18680831,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12640_valid endpointValue12641_valid endpointPass12640_10
theorem atomReplay12640 : Numerics.SpanFeatureBounds (atomOwner ⟨12640,by decide⟩) (atomSpan ⟨12640,by decide⟩) (atomLeft ⟨12640,by decide⟩) (atomRight ⟨12640,by decide⟩) := by
  have hs : atomSpan ⟨12640,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12640,by decide⟩ = (⟨63044351,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12640,by decide⟩ = (⟨18680831,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12640_0_0j0
  · exact n12640_0_0j1
  · exact n12640_0_0j2
  · exact n12640_0_0j3
  · exact n12640_0_0j4
  · exact n12640_0_0j5
  · exact n12640_0_0j6
  · exact n12640_0_0j7
  · exact n12640_0_0j8
  · exact n12640_0_0j9
  · exact n12640_0_0j10
private theorem n12641_0_0j0 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12641_0_0v (by simp) n12641_0_0t0
private theorem n12641_0_0j1 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12641_0_0v (by simp) n12641_0_0t1
private theorem n12641_0_0j2 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12641_0_0v (by simp) n12641_0_0t2
private theorem n12641_0_0j3 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12641_0_0v (by simp) n12641_0_0t3
private theorem n12641_0_0j5 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12641_0_0v (by simp) n12641_0_0t5
private theorem n12641_0_0j6 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12641_0_0v (fun _ => activeSpan142) n12641_0_0t6
private theorem n12641_0_0j7 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12641_0_0v (by simp) n12641_0_0t7
private theorem n12641_0_0j8 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12641_0_0v (by simp) n12641_0_0t8
private theorem n12641_0_0j9 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12641_0_0v (by simp) n12641_0_0t9
private theorem n12641_0_0j4 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12641_valid endpointValue12642_valid endpointPass12641_4
private theorem n12641_0_0j10 : SpanFeatureComponent (atomOwner ⟨12641,by decide⟩) 142 (⟨18680831,26214400,by decide,by decide⟩ : ℚ) (⟨7881407,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12641_valid endpointValue12642_valid endpointPass12641_10
theorem atomReplay12641 : Numerics.SpanFeatureBounds (atomOwner ⟨12641,by decide⟩) (atomSpan ⟨12641,by decide⟩) (atomLeft ⟨12641,by decide⟩) (atomRight ⟨12641,by decide⟩) := by
  have hs : atomSpan ⟨12641,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12641,by decide⟩ = (⟨18680831,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12641,by decide⟩ = (⟨7881407,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12641_0_0j0
  · exact n12641_0_0j1
  · exact n12641_0_0j2
  · exact n12641_0_0j3
  · exact n12641_0_0j4
  · exact n12641_0_0j5
  · exact n12641_0_0j6
  · exact n12641_0_0j7
  · exact n12641_0_0j8
  · exact n12641_0_0j9
  · exact n12641_0_0j10
private theorem n12642_0_0j0 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12642_0_0v (by simp) n12642_0_0t0
private theorem n12642_0_0j1 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12642_0_0v (by simp) n12642_0_0t1
private theorem n12642_0_0j2 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12642_0_0v (by simp) n12642_0_0t2
private theorem n12642_0_0j3 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12642_0_0v (by simp) n12642_0_0t3
private theorem n12642_0_0j5 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12642_0_0v (by simp) n12642_0_0t5
private theorem n12642_0_0j6 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12642_0_0v (fun _ => activeSpan142) n12642_0_0t6
private theorem n12642_0_0j7 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12642_0_0v (by simp) n12642_0_0t7
private theorem n12642_0_0j8 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12642_0_0v (by simp) n12642_0_0t8
private theorem n12642_0_0j9 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12642_0_0v (by simp) n12642_0_0t9
private theorem n12642_0_0j4 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12642_valid endpointValue12643_valid endpointPass12642_4
private theorem n12642_0_0j10 : SpanFeatureComponent (atomOwner ⟨12642,by decide⟩) 142 (⟨7881407,11059200,by decide,by decide⟩ : ℚ) (⟨100887527,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12642_valid endpointValue12643_valid endpointPass12642_10
theorem atomReplay12642 : Numerics.SpanFeatureBounds (atomOwner ⟨12642,by decide⟩) (atomSpan ⟨12642,by decide⟩) (atomLeft ⟨12642,by decide⟩) (atomRight ⟨12642,by decide⟩) := by
  have hs : atomSpan ⟨12642,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12642,by decide⟩ = (⟨7881407,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12642,by decide⟩ = (⟨100887527,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12642_0_0j0
  · exact n12642_0_0j1
  · exact n12642_0_0j2
  · exact n12642_0_0j3
  · exact n12642_0_0j4
  · exact n12642_0_0j5
  · exact n12642_0_0j6
  · exact n12642_0_0j7
  · exact n12642_0_0j8
  · exact n12642_0_0j9
  · exact n12642_0_0j10
private theorem n12643_0_0j0 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12643_0_0v (by simp) n12643_0_0t0
private theorem n12643_0_0j1 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12643_0_0v (by simp) n12643_0_0t1
private theorem n12643_0_0j2 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12643_0_0v (by simp) n12643_0_0t2
private theorem n12643_0_0j3 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12643_0_0v (by simp) n12643_0_0t3
private theorem n12643_0_0j5 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12643_0_0v (by simp) n12643_0_0t5
private theorem n12643_0_0j6 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12643_0_0v (fun _ => activeSpan142) n12643_0_0t6
private theorem n12643_0_0j7 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12643_0_0v (by simp) n12643_0_0t7
private theorem n12643_0_0j8 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12643_0_0v (by simp) n12643_0_0t8
private theorem n12643_0_0j9 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12643_0_0v (by simp) n12643_0_0t9
private theorem n12643_0_0j4 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12643_valid endpointValue12644_valid endpointPass12643_4
private theorem n12643_0_0j10 : SpanFeatureComponent (atomOwner ⟨12643,by decide⟩) 142 (⟨100887527,141557760,by decide,by decide⟩ : ℚ) (⟨2335487,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12643_valid endpointValue12644_valid endpointPass12643_10
theorem atomReplay12643 : Numerics.SpanFeatureBounds (atomOwner ⟨12643,by decide⟩) (atomSpan ⟨12643,by decide⟩) (atomLeft ⟨12643,by decide⟩) (atomRight ⟨12643,by decide⟩) := by
  have hs : atomSpan ⟨12643,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12643,by decide⟩ = (⟨100887527,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12643,by decide⟩ = (⟨2335487,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12643_0_0j0
  · exact n12643_0_0j1
  · exact n12643_0_0j2
  · exact n12643_0_0j3
  · exact n12643_0_0j4
  · exact n12643_0_0j5
  · exact n12643_0_0j6
  · exact n12643_0_0j7
  · exact n12643_0_0j8
  · exact n12643_0_0j9
  · exact n12643_0_0j10
private theorem n12644_0_0j0 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12644_0_0v (by simp) n12644_0_0t0
private theorem n12644_0_0j1 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12644_0_0v (by simp) n12644_0_0t1
private theorem n12644_0_0j2 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12644_0_0v (by simp) n12644_0_0t2
private theorem n12644_0_0j3 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12644_0_0v (by simp) n12644_0_0t3
private theorem n12644_0_0j5 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12644_0_0v (by simp) n12644_0_0t5
private theorem n12644_0_0j6 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12644_0_0v (fun _ => activeSpan142) n12644_0_0t6
private theorem n12644_0_0j7 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12644_0_0v (by simp) n12644_0_0t7
private theorem n12644_0_0j8 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12644_0_0v (by simp) n12644_0_0t8
private theorem n12644_0_0j9 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12644_0_0v (by simp) n12644_0_0t9
private theorem n12644_0_0j4 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12644_valid endpointValue12645_valid endpointPass12644_4
private theorem n12644_0_0j10 : SpanFeatureComponent (atomOwner ⟨12644,by decide⟩) 142 (⟨2335487,3276800,by decide,by decide⟩ : ℚ) (⟨504492713,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12644_valid endpointValue12645_valid endpointPass12644_10
theorem atomReplay12644 : Numerics.SpanFeatureBounds (atomOwner ⟨12644,by decide⟩) (atomSpan ⟨12644,by decide⟩) (atomLeft ⟨12644,by decide⟩) (atomRight ⟨12644,by decide⟩) := by
  have hs : atomSpan ⟨12644,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12644,by decide⟩ = (⟨2335487,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12644,by decide⟩ = (⟨504492713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12644_0_0j0
  · exact n12644_0_0j1
  · exact n12644_0_0j2
  · exact n12644_0_0j3
  · exact n12644_0_0j4
  · exact n12644_0_0j5
  · exact n12644_0_0j6
  · exact n12644_0_0j7
  · exact n12644_0_0j8
  · exact n12644_0_0j9
  · exact n12644_0_0j10
private theorem n12645_0_0j0 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12645_0_0v (by simp) n12645_0_0t0
private theorem n12645_0_0j1 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12645_0_0v (by simp) n12645_0_0t1
private theorem n12645_0_0j2 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12645_0_0v (by simp) n12645_0_0t2
private theorem n12645_0_0j3 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12645_0_0v (by simp) n12645_0_0t3
private theorem n12645_0_0j5 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12645_0_0v (by simp) n12645_0_0t5
private theorem n12645_0_0j6 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12645_0_0v (fun _ => activeSpan142) n12645_0_0t6
private theorem n12645_0_0j7 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12645_0_0v (by simp) n12645_0_0t7
private theorem n12645_0_0j8 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12645_0_0v (by simp) n12645_0_0t8
private theorem n12645_0_0j9 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12645_0_0v (by simp) n12645_0_0t9
private theorem n12645_0_0j4 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12645_valid endpointValue12646_valid endpointPass12645_4
private theorem n12645_0_0j10 : SpanFeatureComponent (atomOwner ⟨12645,by decide⟩) 142 (⟨504492713,707788800,by decide,by decide⟩ : ℚ) (⟨985391,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12645_valid endpointValue12646_valid endpointPass12645_10
theorem atomReplay12645 : Numerics.SpanFeatureBounds (atomOwner ⟨12645,by decide⟩) (atomSpan ⟨12645,by decide⟩) (atomLeft ⟨12645,by decide⟩) (atomRight ⟨12645,by decide⟩) := by
  have hs : atomSpan ⟨12645,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12645,by decide⟩ = (⟨504492713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12645,by decide⟩ = (⟨985391,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12645_0_0j0
  · exact n12645_0_0j1
  · exact n12645_0_0j2
  · exact n12645_0_0j3
  · exact n12645_0_0j4
  · exact n12645_0_0j5
  · exact n12645_0_0j6
  · exact n12645_0_0j7
  · exact n12645_0_0j8
  · exact n12645_0_0j9
  · exact n12645_0_0j10
private theorem n12646_0_0j0 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12646_0_0v (by simp) n12646_0_0t0
private theorem n12646_0_0j1 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12646_0_0v (by simp) n12646_0_0t1
private theorem n12646_0_0j2 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12646_0_0v (by simp) n12646_0_0t2
private theorem n12646_0_0j3 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12646_0_0v (by simp) n12646_0_0t3
private theorem n12646_0_0j5 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12646_0_0v (by simp) n12646_0_0t5
private theorem n12646_0_0j6 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12646_0_0v (fun _ => activeSpan142) n12646_0_0t6
private theorem n12646_0_0j7 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12646_0_0v (by simp) n12646_0_0t7
private theorem n12646_0_0j8 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12646_0_0v (by simp) n12646_0_0t8
private theorem n12646_0_0j9 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12646_0_0v (by simp) n12646_0_0t9
private theorem n12646_0_0j4 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12646_valid endpointValue12647_valid endpointPass12646_4
private theorem n12646_0_0j10 : SpanFeatureComponent (atomOwner ⟨12646,by decide⟩) 142 (⟨985391,1382400,by decide,by decide⟩ : ℚ) (⟨18686949,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12646_valid endpointValue12647_valid endpointPass12646_10
theorem atomReplay12646 : Numerics.SpanFeatureBounds (atomOwner ⟨12646,by decide⟩) (atomSpan ⟨12646,by decide⟩) (atomLeft ⟨12646,by decide⟩) (atomRight ⟨12646,by decide⟩) := by
  have hs : atomSpan ⟨12646,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12646,by decide⟩ = (⟨985391,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12646,by decide⟩ = (⟨18686949,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12646_0_0j0
  · exact n12646_0_0j1
  · exact n12646_0_0j2
  · exact n12646_0_0j3
  · exact n12646_0_0j4
  · exact n12646_0_0j5
  · exact n12646_0_0j6
  · exact n12646_0_0j7
  · exact n12646_0_0j8
  · exact n12646_0_0j9
  · exact n12646_0_0j10
private theorem n12647_0_0j0 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12647_0_0v (by simp) n12647_0_0t0
private theorem n12647_0_0j1 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12647_0_0v (by simp) n12647_0_0t1
private theorem n12647_0_0j2 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12647_0_0v (by simp) n12647_0_0t2
private theorem n12647_0_0j3 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12647_0_0v (by simp) n12647_0_0t3
private theorem n12647_0_0j5 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12647_0_0v (by simp) n12647_0_0t5
private theorem n12647_0_0j6 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12647_0_0v (fun _ => activeSpan142) n12647_0_0t6
private theorem n12647_0_0j7 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12647_0_0v (by simp) n12647_0_0t7
private theorem n12647_0_0j8 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12647_0_0v (by simp) n12647_0_0t8
private theorem n12647_0_0j9 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12647_0_0v (by simp) n12647_0_0t9
private theorem n12647_0_0j4 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12647_valid endpointValue12648_valid endpointPass12647_4
private theorem n12647_0_0j10 : SpanFeatureComponent (atomOwner ⟨12647,by decide⟩) 142 (⟨18686949,26214400,by decide,by decide⟩ : ℚ) (⟨2522875,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12647_valid endpointValue12648_valid endpointPass12647_10
theorem atomReplay12647 : Numerics.SpanFeatureBounds (atomOwner ⟨12647,by decide⟩) (atomSpan ⟨12647,by decide⟩) (atomLeft ⟨12647,by decide⟩) (atomRight ⟨12647,by decide⟩) := by
  have hs : atomSpan ⟨12647,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12647,by decide⟩ = (⟨18686949,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12647,by decide⟩ = (⟨2522875,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12647_0_0j0
  · exact n12647_0_0j1
  · exact n12647_0_0j2
  · exact n12647_0_0j3
  · exact n12647_0_0j4
  · exact n12647_0_0j5
  · exact n12647_0_0j6
  · exact n12647_0_0j7
  · exact n12647_0_0j8
  · exact n12647_0_0j9
  · exact n12647_0_0j10
private theorem n12648_0_0j0 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12648_0_0v (by simp) n12648_0_0t0
private theorem n12648_0_0j1 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12648_0_0v (by simp) n12648_0_0t1
private theorem n12648_0_0j2 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12648_0_0v (by simp) n12648_0_0t2
private theorem n12648_0_0j3 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12648_0_0v (by simp) n12648_0_0t3
private theorem n12648_0_0j5 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12648_0_0v (by simp) n12648_0_0t5
private theorem n12648_0_0j6 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12648_0_0v (fun _ => activeSpan142) n12648_0_0t6
private theorem n12648_0_0j7 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12648_0_0v (by simp) n12648_0_0t7
private theorem n12648_0_0j8 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12648_0_0v (by simp) n12648_0_0t8
private theorem n12648_0_0j9 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12648_0_0v (by simp) n12648_0_0t9
private theorem n12648_0_0j4 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12648_valid endpointValue12649_valid endpointPass12648_4
private theorem n12648_0_0j10 : SpanFeatureComponent (atomOwner ⟨12648,by decide⟩) 142 (⟨2522875,3538944,by decide,by decide⟩ : ℚ) (⟨504602317,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12648_valid endpointValue12649_valid endpointPass12648_10
theorem atomReplay12648 : Numerics.SpanFeatureBounds (atomOwner ⟨12648,by decide⟩) (atomSpan ⟨12648,by decide⟩) (atomLeft ⟨12648,by decide⟩) (atomRight ⟨12648,by decide⟩) := by
  have hs : atomSpan ⟨12648,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12648,by decide⟩ = (⟨2522875,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12648,by decide⟩ = (⟨504602317,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12648_0_0j0
  · exact n12648_0_0j1
  · exact n12648_0_0j2
  · exact n12648_0_0j3
  · exact n12648_0_0j4
  · exact n12648_0_0j5
  · exact n12648_0_0j6
  · exact n12648_0_0j7
  · exact n12648_0_0j8
  · exact n12648_0_0j9
  · exact n12648_0_0j10
private theorem n12649_0_0j0 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12649_0_0v (by simp) n12649_0_0t0
private theorem n12649_0_0j1 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12649_0_0v (by simp) n12649_0_0t1
private theorem n12649_0_0j2 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12649_0_0v (by simp) n12649_0_0t2
private theorem n12649_0_0j3 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12649_0_0v (by simp) n12649_0_0t3
private theorem n12649_0_0j5 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12649_0_0v (by simp) n12649_0_0t5
private theorem n12649_0_0j6 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12649_0_0v (fun _ => activeSpan142) n12649_0_0t6
private theorem n12649_0_0j7 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12649_0_0v (by simp) n12649_0_0t7
private theorem n12649_0_0j8 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12649_0_0v (by simp) n12649_0_0t8
private theorem n12649_0_0j9 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12649_0_0v (by simp) n12649_0_0t9
private theorem n12649_0_0j4 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12649_valid endpointValue12650_valid endpointPass12649_4
private theorem n12649_0_0j10 : SpanFeatureComponent (atomOwner ⟨12649,by decide⟩) 142 (⟨504602317,707788800,by decide,by decide⟩ : ℚ) (⟨292031,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12649_valid endpointValue12650_valid endpointPass12649_10
theorem atomReplay12649 : Numerics.SpanFeatureBounds (atomOwner ⟨12649,by decide⟩) (atomSpan ⟨12649,by decide⟩) (atomLeft ⟨12649,by decide⟩) (atomRight ⟨12649,by decide⟩) := by
  have hs : atomSpan ⟨12649,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12649,by decide⟩ = (⟨504602317,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12649,by decide⟩ = (⟨292031,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12649_0_0j0
  · exact n12649_0_0j1
  · exact n12649_0_0j2
  · exact n12649_0_0j3
  · exact n12649_0_0j4
  · exact n12649_0_0j5
  · exact n12649_0_0j6
  · exact n12649_0_0j7
  · exact n12649_0_0j8
  · exact n12649_0_0j9
  · exact n12649_0_0j10
private theorem n12650_0_0j0 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12650_0_0v (by simp) n12650_0_0t0
private theorem n12650_0_0j1 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12650_0_0v (by simp) n12650_0_0t1
private theorem n12650_0_0j2 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12650_0_0v (by simp) n12650_0_0t2
private theorem n12650_0_0j3 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12650_0_0v (by simp) n12650_0_0t3
private theorem n12650_0_0j5 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12650_0_0v (by simp) n12650_0_0t5
private theorem n12650_0_0j6 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12650_0_0v (fun _ => activeSpan142) n12650_0_0t6
private theorem n12650_0_0j7 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12650_0_0v (by simp) n12650_0_0t7
private theorem n12650_0_0j8 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12650_0_0v (by simp) n12650_0_0t8
private theorem n12650_0_0j9 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12650_0_0v (by simp) n12650_0_0t9
private theorem n12650_0_0j4 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12650_valid endpointValue12651_valid endpointPass12650_4
private theorem n12650_0_0j10 : SpanFeatureComponent (atomOwner ⟨12650,by decide⟩) 142 (⟨292031,409600,by decide,by decide⟩ : ℚ) (⟨504656747,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12650_valid endpointValue12651_valid endpointPass12650_10
theorem atomReplay12650 : Numerics.SpanFeatureBounds (atomOwner ⟨12650,by decide⟩) (atomSpan ⟨12650,by decide⟩) (atomLeft ⟨12650,by decide⟩) (atomRight ⟨12650,by decide⟩) := by
  have hs : atomSpan ⟨12650,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12650,by decide⟩ = (⟨292031,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12650,by decide⟩ = (⟨504656747,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12650_0_0j0
  · exact n12650_0_0j1
  · exact n12650_0_0j2
  · exact n12650_0_0j3
  · exact n12650_0_0j4
  · exact n12650_0_0j5
  · exact n12650_0_0j6
  · exact n12650_0_0j7
  · exact n12650_0_0j8
  · exact n12650_0_0j9
  · exact n12650_0_0j10
private theorem n12651_0_0j0 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12651_0_0v (by simp) n12651_0_0t0
private theorem n12651_0_0j1 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12651_0_0v (by simp) n12651_0_0t1
private theorem n12651_0_0j2 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12651_0_0v (by simp) n12651_0_0t2
private theorem n12651_0_0j3 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12651_0_0v (by simp) n12651_0_0t3
private theorem n12651_0_0j5 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12651_0_0v (by simp) n12651_0_0t5
private theorem n12651_0_0j6 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12651_0_0v (fun _ => activeSpan142) n12651_0_0t6
private theorem n12651_0_0j7 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12651_0_0v (by simp) n12651_0_0t7
private theorem n12651_0_0j8 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12651_0_0v (by simp) n12651_0_0t8
private theorem n12651_0_0j9 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12651_0_0v (by simp) n12651_0_0t9
private theorem n12651_0_0j4 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12651_valid endpointValue12652_valid endpointPass12651_4
private theorem n12651_0_0j10 : SpanFeatureComponent (atomOwner ⟨12651,by decide⟩) 142 (⟨504656747,707788800,by decide,by decide⟩ : ℚ) (⟨63085481,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12651_valid endpointValue12652_valid endpointPass12651_10
theorem atomReplay12651 : Numerics.SpanFeatureBounds (atomOwner ⟨12651,by decide⟩) (atomSpan ⟨12651,by decide⟩) (atomLeft ⟨12651,by decide⟩) (atomRight ⟨12651,by decide⟩) := by
  have hs : atomSpan ⟨12651,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12651,by decide⟩ = (⟨504656747,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12651,by decide⟩ = (⟨63085481,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12651_0_0j0
  · exact n12651_0_0j1
  · exact n12651_0_0j2
  · exact n12651_0_0j3
  · exact n12651_0_0j4
  · exact n12651_0_0j5
  · exact n12651_0_0j6
  · exact n12651_0_0j7
  · exact n12651_0_0j8
  · exact n12651_0_0j9
  · exact n12651_0_0j10
private theorem n12652_0_0j0 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12652_0_0v (by simp) n12652_0_0t0
private theorem n12652_0_0j1 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12652_0_0v (by simp) n12652_0_0t1
private theorem n12652_0_0j2 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12652_0_0v (by simp) n12652_0_0t2
private theorem n12652_0_0j3 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12652_0_0v (by simp) n12652_0_0t3
private theorem n12652_0_0j5 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12652_0_0v (by simp) n12652_0_0t5
private theorem n12652_0_0j6 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12652_0_0v (fun _ => activeSpan142) n12652_0_0t6
private theorem n12652_0_0j7 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12652_0_0v (by simp) n12652_0_0t7
private theorem n12652_0_0j8 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12652_0_0v (by simp) n12652_0_0t8
private theorem n12652_0_0j9 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12652_0_0v (by simp) n12652_0_0t9
private theorem n12652_0_0j4 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12652_valid endpointValue12653_valid endpointPass12652_4
private theorem n12652_0_0j10 : SpanFeatureComponent (atomOwner ⟨12652,by decide⟩) 142 (⟨63085481,88473600,by decide,by decide⟩ : ℚ) (⟨123227,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12652_valid endpointValue12653_valid endpointPass12652_10
theorem atomReplay12652 : Numerics.SpanFeatureBounds (atomOwner ⟨12652,by decide⟩) (atomSpan ⟨12652,by decide⟩) (atomLeft ⟨12652,by decide⟩) (atomRight ⟨12652,by decide⟩) := by
  have hs : atomSpan ⟨12652,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12652,by decide⟩ = (⟨63085481,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12652,by decide⟩ = (⟨123227,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12652_0_0j0
  · exact n12652_0_0j1
  · exact n12652_0_0j2
  · exact n12652_0_0j3
  · exact n12652_0_0j4
  · exact n12652_0_0j5
  · exact n12652_0_0j6
  · exact n12652_0_0j7
  · exact n12652_0_0j8
  · exact n12652_0_0j9
  · exact n12652_0_0j10
private theorem n12653_0_0j0 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12653_0_0v (by simp) n12653_0_0t0
private theorem n12653_0_0j1 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12653_0_0v (by simp) n12653_0_0t1
private theorem n12653_0_0j2 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12653_0_0v (by simp) n12653_0_0t2
private theorem n12653_0_0j3 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12653_0_0v (by simp) n12653_0_0t3
private theorem n12653_0_0j5 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12653_0_0v (by simp) n12653_0_0t5
private theorem n12653_0_0j6 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12653_0_0v (fun _ => activeSpan142) n12653_0_0t6
private theorem n12653_0_0j7 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12653_0_0v (by simp) n12653_0_0t7
private theorem n12653_0_0j8 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12653_0_0v (by simp) n12653_0_0t8
private theorem n12653_0_0j9 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12653_0_0v (by simp) n12653_0_0t9
private theorem n12653_0_0j4 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12653_valid endpointValue12654_valid endpointPass12653_4
private theorem n12653_0_0j10 : SpanFeatureComponent (atomOwner ⟨12653,by decide⟩) 142 (⟨123227,172800,by decide,by decide⟩ : ℚ) (⟨2336997,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12653_valid endpointValue12654_valid endpointPass12653_10
theorem atomReplay12653 : Numerics.SpanFeatureBounds (atomOwner ⟨12653,by decide⟩) (atomSpan ⟨12653,by decide⟩) (atomLeft ⟨12653,by decide⟩) (atomRight ⟨12653,by decide⟩) := by
  have hs : atomSpan ⟨12653,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12653,by decide⟩ = (⟨123227,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12653,by decide⟩ = (⟨2336997,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12653_0_0j0
  · exact n12653_0_0j1
  · exact n12653_0_0j2
  · exact n12653_0_0j3
  · exact n12653_0_0j4
  · exact n12653_0_0j5
  · exact n12653_0_0j6
  · exact n12653_0_0j7
  · exact n12653_0_0j8
  · exact n12653_0_0j9
  · exact n12653_0_0j10
private theorem n12654_0_0j0 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12654_0_0v (by simp) n12654_0_0t0
private theorem n12654_0_0j1 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12654_0_0v (by simp) n12654_0_0t1
private theorem n12654_0_0j2 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12654_0_0v (by simp) n12654_0_0t2
private theorem n12654_0_0j3 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12654_0_0v (by simp) n12654_0_0t3
private theorem n12654_0_0j5 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12654_0_0v (by simp) n12654_0_0t5
private theorem n12654_0_0j6 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12654_0_0v (fun _ => activeSpan142) n12654_0_0t6
private theorem n12654_0_0j7 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12654_0_0v (by simp) n12654_0_0t7
private theorem n12654_0_0j8 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12654_0_0v (by simp) n12654_0_0t8
private theorem n12654_0_0j9 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12654_0_0v (by simp) n12654_0_0t9
private theorem n12654_0_0j4 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12654_valid endpointValue12655_valid endpointPass12654_4
private theorem n12654_0_0j10 : SpanFeatureComponent (atomOwner ⟨12654,by decide⟩) 142 (⟨2336997,3276800,by decide,by decide⟩ : ℚ) (⟨1577639,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12654_valid endpointValue12655_valid endpointPass12654_10
theorem atomReplay12654 : Numerics.SpanFeatureBounds (atomOwner ⟨12654,by decide⟩) (atomSpan ⟨12654,by decide⟩) (atomLeft ⟨12654,by decide⟩) (atomRight ⟨12654,by decide⟩) := by
  have hs : atomSpan ⟨12654,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12654,by decide⟩ = (⟨2336997,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12654,by decide⟩ = (⟨1577639,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12654_0_0j0
  · exact n12654_0_0j1
  · exact n12654_0_0j2
  · exact n12654_0_0j3
  · exact n12654_0_0j4
  · exact n12654_0_0j5
  · exact n12654_0_0j6
  · exact n12654_0_0j7
  · exact n12654_0_0j8
  · exact n12654_0_0j9
  · exact n12654_0_0j10
private theorem n12655_0_0j0 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12655_0_0v (by simp) n12655_0_0t0
private theorem n12655_0_0j1 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12655_0_0v (by simp) n12655_0_0t1
private theorem n12655_0_0j2 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12655_0_0v (by simp) n12655_0_0t2
private theorem n12655_0_0j3 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12655_0_0v (by simp) n12655_0_0t3
private theorem n12655_0_0j5 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12655_0_0v (by simp) n12655_0_0t5
private theorem n12655_0_0j6 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12655_0_0v (fun _ => activeSpan142) n12655_0_0t6
private theorem n12655_0_0j7 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12655_0_0v (by simp) n12655_0_0t7
private theorem n12655_0_0j8 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12655_0_0v (by simp) n12655_0_0t8
private theorem n12655_0_0j9 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12655_0_0v (by simp) n12655_0_0t9
private theorem n12655_0_0j4 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12655_valid endpointValue12656_valid endpointPass12655_4
private theorem n12655_0_0j10 : SpanFeatureComponent (atomOwner ⟨12655,by decide⟩) 142 (⟨1577639,2211840,by decide,by decide⟩ : ℚ) (⟨63112141,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12655_valid endpointValue12656_valid endpointPass12655_10
theorem atomReplay12655 : Numerics.SpanFeatureBounds (atomOwner ⟨12655,by decide⟩) (atomSpan ⟨12655,by decide⟩) (atomLeft ⟨12655,by decide⟩) (atomRight ⟨12655,by decide⟩) := by
  have hs : atomSpan ⟨12655,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12655,by decide⟩ = (⟨1577639,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12655,by decide⟩ = (⟨63112141,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12655_0_0j0
  · exact n12655_0_0j1
  · exact n12655_0_0j2
  · exact n12655_0_0j3
  · exact n12655_0_0j4
  · exact n12655_0_0j5
  · exact n12655_0_0j6
  · exact n12655_0_0j7
  · exact n12655_0_0j8
  · exact n12655_0_0j9
  · exact n12655_0_0j10
private theorem n12656_0_0j0 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12656_0_0v (by simp) n12656_0_0t0
private theorem n12656_0_0j1 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12656_0_0v (by simp) n12656_0_0t1
private theorem n12656_0_0j2 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12656_0_0v (by simp) n12656_0_0t2
private theorem n12656_0_0j3 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12656_0_0v (by simp) n12656_0_0t3
private theorem n12656_0_0j5 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12656_0_0v (by simp) n12656_0_0t5
private theorem n12656_0_0j6 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12656_0_0v (fun _ => activeSpan142) n12656_0_0t6
private theorem n12656_0_0j7 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12656_0_0v (by simp) n12656_0_0t7
private theorem n12656_0_0j8 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12656_0_0v (by simp) n12656_0_0t8
private theorem n12656_0_0j9 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12656_0_0v (by simp) n12656_0_0t9
private theorem n12656_0_0j4 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12656_valid endpointValue12657_valid endpointPass12656_4
private theorem n12656_0_0j10 : SpanFeatureComponent (atomOwner ⟨12656,by decide⟩) 142 (⟨63112141,88473600,by decide,by decide⟩ : ℚ) (⟨36527,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12656_valid endpointValue12657_valid endpointPass12656_10
theorem atomReplay12656 : Numerics.SpanFeatureBounds (atomOwner ⟨12656,by decide⟩) (atomSpan ⟨12656,by decide⟩) (atomLeft ⟨12656,by decide⟩) (atomRight ⟨12656,by decide⟩) := by
  have hs : atomSpan ⟨12656,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12656,by decide⟩ = (⟨63112141,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12656,by decide⟩ = (⟨36527,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12656_0_0j0
  · exact n12656_0_0j1
  · exact n12656_0_0j2
  · exact n12656_0_0j3
  · exact n12656_0_0j4
  · exact n12656_0_0j5
  · exact n12656_0_0j6
  · exact n12656_0_0j7
  · exact n12656_0_0j8
  · exact n12656_0_0j9
  · exact n12656_0_0j10
private theorem n12657_0_0j0 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12657_0_0v (by simp) n12657_0_0t0
private theorem n12657_0_0j1 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12657_0_0v (by simp) n12657_0_0t1
private theorem n12657_0_0j2 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12657_0_0v (by simp) n12657_0_0t2
private theorem n12657_0_0j3 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12657_0_0v (by simp) n12657_0_0t3
private theorem n12657_0_0j5 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12657_0_0v (by simp) n12657_0_0t5
private theorem n12657_0_0j6 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12657_0_0v (fun _ => activeSpan142) n12657_0_0t6
private theorem n12657_0_0j7 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12657_0_0v (by simp) n12657_0_0t7
private theorem n12657_0_0j8 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12657_0_0v (by simp) n12657_0_0t8
private theorem n12657_0_0j9 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12657_0_0v (by simp) n12657_0_0t9
private theorem n12657_0_0j4 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12657_valid endpointValue12658_valid endpointPass12657_4
private theorem n12657_0_0j10 : SpanFeatureComponent (atomOwner ⟨12657,by decide⟩) 142 (⟨36527,51200,by decide,by decide⟩ : ℚ) (⟨63125099,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12657_valid endpointValue12658_valid endpointPass12657_10
theorem atomReplay12657 : Numerics.SpanFeatureBounds (atomOwner ⟨12657,by decide⟩) (atomSpan ⟨12657,by decide⟩) (atomLeft ⟨12657,by decide⟩) (atomRight ⟨12657,by decide⟩) := by
  have hs : atomSpan ⟨12657,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12657,by decide⟩ = (⟨36527,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12657,by decide⟩ = (⟨63125099,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12657_0_0j0
  · exact n12657_0_0j1
  · exact n12657_0_0j2
  · exact n12657_0_0j3
  · exact n12657_0_0j4
  · exact n12657_0_0j5
  · exact n12657_0_0j6
  · exact n12657_0_0j7
  · exact n12657_0_0j8
  · exact n12657_0_0j9
  · exact n12657_0_0j10
private theorem n12658_0_0j0 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12658_0_0v (by simp) n12658_0_0t0
private theorem n12658_0_0j1 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12658_0_0v (by simp) n12658_0_0t1
private theorem n12658_0_0j2 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12658_0_0v (by simp) n12658_0_0t2
private theorem n12658_0_0j3 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12658_0_0v (by simp) n12658_0_0t3
private theorem n12658_0_0j5 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12658_0_0v (by simp) n12658_0_0t5
private theorem n12658_0_0j6 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12658_0_0v (fun _ => activeSpan142) n12658_0_0t6
private theorem n12658_0_0j7 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12658_0_0v (by simp) n12658_0_0t7
private theorem n12658_0_0j8 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12658_0_0v (by simp) n12658_0_0t8
private theorem n12658_0_0j9 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12658_0_0v (by simp) n12658_0_0t9
private theorem n12658_0_0j4 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12658_valid endpointValue12659_valid endpointPass12658_4
private theorem n12658_0_0j10 : SpanFeatureComponent (atomOwner ⟨12658,by decide⟩) 142 (⟨63125099,88473600,by decide,by decide⟩ : ℚ) (⟨7891433,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12658_valid endpointValue12659_valid endpointPass12658_10
theorem atomReplay12658 : Numerics.SpanFeatureBounds (atomOwner ⟨12658,by decide⟩) (atomSpan ⟨12658,by decide⟩) (atomLeft ⟨12658,by decide⟩) (atomRight ⟨12658,by decide⟩) := by
  have hs : atomSpan ⟨12658,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12658,by decide⟩ = (⟨63125099,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12658,by decide⟩ = (⟨7891433,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12658_0_0j0
  · exact n12658_0_0j1
  · exact n12658_0_0j2
  · exact n12658_0_0j3
  · exact n12658_0_0j4
  · exact n12658_0_0j5
  · exact n12658_0_0j6
  · exact n12658_0_0j7
  · exact n12658_0_0j8
  · exact n12658_0_0j9
  · exact n12658_0_0j10
private theorem n12659_0_0j0 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12659_0_0v (by simp) n12659_0_0t0
private theorem n12659_0_0j1 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12659_0_0v (by simp) n12659_0_0t1
private theorem n12659_0_0j2 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12659_0_0v (by simp) n12659_0_0t2
private theorem n12659_0_0j3 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12659_0_0v (by simp) n12659_0_0t3
private theorem n12659_0_0j5 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12659_0_0v (by simp) n12659_0_0t5
private theorem n12659_0_0j6 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12659_0_0v (fun _ => activeSpan142) n12659_0_0t6
private theorem n12659_0_0j7 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12659_0_0v (by simp) n12659_0_0t7
private theorem n12659_0_0j8 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12659_0_0v (by simp) n12659_0_0t8
private theorem n12659_0_0j9 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12659_0_0v (by simp) n12659_0_0t9
private theorem n12659_0_0j4 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12659_valid endpointValue12660_valid endpointPass12659_4
private theorem n12659_0_0j10 : SpanFeatureComponent (atomOwner ⟨12659,by decide⟩) 142 (⟨7891433,11059200,by decide,by decide⟩ : ℚ) (⟨467687,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12659_valid endpointValue12660_valid endpointPass12659_10
theorem atomReplay12659 : Numerics.SpanFeatureBounds (atomOwner ⟨12659,by decide⟩) (atomSpan ⟨12659,by decide⟩) (atomLeft ⟨12659,by decide⟩) (atomRight ⟨12659,by decide⟩) := by
  have hs : atomSpan ⟨12659,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12659,by decide⟩ = (⟨7891433,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12659,by decide⟩ = (⟨467687,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12659_0_0j0
  · exact n12659_0_0j1
  · exact n12659_0_0j2
  · exact n12659_0_0j3
  · exact n12659_0_0j4
  · exact n12659_0_0j5
  · exact n12659_0_0j6
  · exact n12659_0_0j7
  · exact n12659_0_0j8
  · exact n12659_0_0j9
  · exact n12659_0_0j10
private theorem n12660_0_0j0 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12660_0_0v (by simp) n12660_0_0t0
private theorem n12660_0_0j1 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12660_0_0v (by simp) n12660_0_0t1
private theorem n12660_0_0j2 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12660_0_0v (by simp) n12660_0_0t2
private theorem n12660_0_0j3 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12660_0_0v (by simp) n12660_0_0t3
private theorem n12660_0_0j5 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12660_0_0v (by simp) n12660_0_0t5
private theorem n12660_0_0j6 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12660_0_0v (fun _ => activeSpan142) n12660_0_0t6
private theorem n12660_0_0j7 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12660_0_0v (by simp) n12660_0_0t7
private theorem n12660_0_0j8 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12660_0_0v (by simp) n12660_0_0t8
private theorem n12660_0_0j9 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12660_0_0v (by simp) n12660_0_0t9
private theorem n12660_0_0j4 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12660_valid endpointValue12661_valid endpointPass12660_4
private theorem n12660_0_0j10 : SpanFeatureComponent (atomOwner ⟨12660,by decide⟩) 142 (⟨467687,655360,by decide,by decide⟩ : ℚ) (⟨1927,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12660_valid endpointValue12661_valid endpointPass12660_10
theorem atomReplay12660 : Numerics.SpanFeatureBounds (atomOwner ⟨12660,by decide⟩) (atomSpan ⟨12660,by decide⟩) (atomLeft ⟨12660,by decide⟩) (atomRight ⟨12660,by decide⟩) := by
  have hs : atomSpan ⟨12660,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12660,by decide⟩ = (⟨467687,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12660,by decide⟩ = (⟨1927,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12660_0_0j0
  · exact n12660_0_0j1
  · exact n12660_0_0j2
  · exact n12660_0_0j3
  · exact n12660_0_0j4
  · exact n12660_0_0j5
  · exact n12660_0_0j6
  · exact n12660_0_0j7
  · exact n12660_0_0j8
  · exact n12660_0_0j9
  · exact n12660_0_0j10
private theorem n12661_0_0j0 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12661_0_0v (by simp) n12661_0_0t0
private theorem n12661_0_0j1 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12661_0_0v (by simp) n12661_0_0t1
private theorem n12661_0_0j2 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12661_0_0v (by simp) n12661_0_0t2
private theorem n12661_0_0j3 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12661_0_0v (by simp) n12661_0_0t3
private theorem n12661_0_0j5 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12661_0_0v (by simp) n12661_0_0t5
private theorem n12661_0_0j6 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12661_0_0v (fun _ => activeSpan142) n12661_0_0t6
private theorem n12661_0_0j7 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12661_0_0v (by simp) n12661_0_0t7
private theorem n12661_0_0j8 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12661_0_0v (by simp) n12661_0_0t8
private theorem n12661_0_0j9 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12661_0_0v (by simp) n12661_0_0t9
private theorem n12661_0_0j4 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12661_valid endpointValue12662_valid endpointPass12661_4
private theorem n12661_0_0j10 : SpanFeatureComponent (atomOwner ⟨12661,by decide⟩) 142 (⟨1927,2700,by decide,by decide⟩ : ℚ) (⟨63150031,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12661_valid endpointValue12662_valid endpointPass12661_10
theorem atomReplay12661 : Numerics.SpanFeatureBounds (atomOwner ⟨12661,by decide⟩) (atomSpan ⟨12661,by decide⟩) (atomLeft ⟨12661,by decide⟩) (atomRight ⟨12661,by decide⟩) := by
  have hs : atomSpan ⟨12661,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12661,by decide⟩ = (⟨1927,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12661,by decide⟩ = (⟨63150031,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12661_0_0j0
  · exact n12661_0_0j1
  · exact n12661_0_0j2
  · exact n12661_0_0j3
  · exact n12661_0_0j4
  · exact n12661_0_0j5
  · exact n12661_0_0j6
  · exact n12661_0_0j7
  · exact n12661_0_0j8
  · exact n12661_0_0j9
  · exact n12661_0_0j10
private theorem n12662_0_0j0 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12662_0_0v (by simp) n12662_0_0t0
private theorem n12662_0_0j1 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12662_0_0v (by simp) n12662_0_0t1
private theorem n12662_0_0j2 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12662_0_0v (by simp) n12662_0_0t2
private theorem n12662_0_0j3 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12662_0_0v (by simp) n12662_0_0t3
private theorem n12662_0_0j5 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12662_0_0v (by simp) n12662_0_0t5
private theorem n12662_0_0j6 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12662_0_0v (fun _ => activeSpan142) n12662_0_0t6
private theorem n12662_0_0j7 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12662_0_0v (by simp) n12662_0_0t7
private theorem n12662_0_0j8 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12662_0_0v (by simp) n12662_0_0t8
private theorem n12662_0_0j9 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12662_0_0v (by simp) n12662_0_0t9
private theorem n12662_0_0j4 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12662_valid endpointValue12663_valid endpointPass12662_4
private theorem n12662_0_0j10 : SpanFeatureComponent (atomOwner ⟨12662,by decide⟩) 142 (⟨63150031,88473600,by decide,by decide⟩ : ℚ) (⟨292389,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12662_valid endpointValue12663_valid endpointPass12662_10
theorem atomReplay12662 : Numerics.SpanFeatureBounds (atomOwner ⟨12662,by decide⟩) (atomSpan ⟨12662,by decide⟩) (atomLeft ⟨12662,by decide⟩) (atomRight ⟨12662,by decide⟩) := by
  have hs : atomSpan ⟨12662,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12662,by decide⟩ = (⟨63150031,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12662,by decide⟩ = (⟨292389,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12662_0_0j0
  · exact n12662_0_0j1
  · exact n12662_0_0j2
  · exact n12662_0_0j3
  · exact n12662_0_0j4
  · exact n12662_0_0j5
  · exact n12662_0_0j6
  · exact n12662_0_0j7
  · exact n12662_0_0j8
  · exact n12662_0_0j9
  · exact n12662_0_0j10
private theorem n12663_0_0j0 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12663_0_0v (by simp) n12663_0_0t0
private theorem n12663_0_0j1 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12663_0_0v (by simp) n12663_0_0t1
private theorem n12663_0_0j2 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12663_0_0v (by simp) n12663_0_0t2
private theorem n12663_0_0j3 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12663_0_0v (by simp) n12663_0_0t3
private theorem n12663_0_0j5 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12663_0_0v (by simp) n12663_0_0t5
private theorem n12663_0_0j6 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12663_0_0v (fun _ => activeSpan142) n12663_0_0t6
private theorem n12663_0_0j7 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12663_0_0v (by simp) n12663_0_0t7
private theorem n12663_0_0j8 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12663_0_0v (by simp) n12663_0_0t8
private theorem n12663_0_0j9 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12663_0_0v (by simp) n12663_0_0t9
private theorem n12663_0_0j4 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12663_valid endpointValue12664_valid endpointPass12663_4
private theorem n12663_0_0j10 : SpanFeatureComponent (atomOwner ⟨12663,by decide⟩) 142 (⟨292389,409600,by decide,by decide⟩ : ℚ) (⟨63161909,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12663_valid endpointValue12664_valid endpointPass12663_10
theorem atomReplay12663 : Numerics.SpanFeatureBounds (atomOwner ⟨12663,by decide⟩) (atomSpan ⟨12663,by decide⟩) (atomLeft ⟨12663,by decide⟩) (atomRight ⟨12663,by decide⟩) := by
  have hs : atomSpan ⟨12663,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12663,by decide⟩ = (⟨292389,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12663,by decide⟩ = (⟨63161909,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12663_0_0j0
  · exact n12663_0_0j1
  · exact n12663_0_0j2
  · exact n12663_0_0j3
  · exact n12663_0_0j4
  · exact n12663_0_0j5
  · exact n12663_0_0j6
  · exact n12663_0_0j7
  · exact n12663_0_0j8
  · exact n12663_0_0j9
  · exact n12663_0_0j10
private theorem n12664_0_0j0 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12664_0_0v (by simp) n12664_0_0t0
private theorem n12664_0_0j1 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12664_0_0v (by simp) n12664_0_0t1
private theorem n12664_0_0j2 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12664_0_0v (by simp) n12664_0_0t2
private theorem n12664_0_0j3 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12664_0_0v (by simp) n12664_0_0t3
private theorem n12664_0_0j5 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12664_0_0v (by simp) n12664_0_0t5
private theorem n12664_0_0j6 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12664_0_0v (fun _ => activeSpan142) n12664_0_0t6
private theorem n12664_0_0j7 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12664_0_0v (by simp) n12664_0_0t7
private theorem n12664_0_0j8 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12664_0_0v (by simp) n12664_0_0t8
private theorem n12664_0_0j9 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12664_0_0v (by simp) n12664_0_0t9
private theorem n12664_0_0j4 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12664_valid endpointValue12665_valid endpointPass12664_4
private theorem n12664_0_0j10 : SpanFeatureComponent (atomOwner ⟨12664,by decide⟩) 142 (⟨63161909,88473600,by decide,by decide⟩ : ℚ) (⟨197399,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12664_valid endpointValue12665_valid endpointPass12664_10
theorem atomReplay12664 : Numerics.SpanFeatureBounds (atomOwner ⟨12664,by decide⟩) (atomSpan ⟨12664,by decide⟩) (atomLeft ⟨12664,by decide⟩) (atomRight ⟨12664,by decide⟩) := by
  have hs : atomSpan ⟨12664,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12664,by decide⟩ = (⟨63161909,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12664,by decide⟩ = (⟨197399,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12664_0_0j0
  · exact n12664_0_0j1
  · exact n12664_0_0j2
  · exact n12664_0_0j3
  · exact n12664_0_0j4
  · exact n12664_0_0j5
  · exact n12664_0_0j6
  · exact n12664_0_0j7
  · exact n12664_0_0j8
  · exact n12664_0_0j9
  · exact n12664_0_0j10
private theorem n12665_0_0j0 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12665_0_0v (by simp) n12665_0_0t0
private theorem n12665_0_0j1 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12665_0_0v (by simp) n12665_0_0t1
private theorem n12665_0_0j2 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12665_0_0v (by simp) n12665_0_0t2
private theorem n12665_0_0j3 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12665_0_0v (by simp) n12665_0_0t3
private theorem n12665_0_0j5 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12665_0_0v (by simp) n12665_0_0t5
private theorem n12665_0_0j6 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12665_0_0v (fun _ => activeSpan142) n12665_0_0t6
private theorem n12665_0_0j7 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12665_0_0v (by simp) n12665_0_0t7
private theorem n12665_0_0j8 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12665_0_0v (by simp) n12665_0_0t8
private theorem n12665_0_0j9 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12665_0_0v (by simp) n12665_0_0t9
private theorem n12665_0_0j4 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12665_valid endpointValue12666_valid endpointPass12665_4
private theorem n12665_0_0j10 : SpanFeatureComponent (atomOwner ⟨12665,by decide⟩) 142 (⟨197399,276480,by decide,by decide⟩ : ℚ) (⟨2339753,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12665_valid endpointValue12666_valid endpointPass12665_10
theorem atomReplay12665 : Numerics.SpanFeatureBounds (atomOwner ⟨12665,by decide⟩) (atomSpan ⟨12665,by decide⟩) (atomLeft ⟨12665,by decide⟩) (atomRight ⟨12665,by decide⟩) := by
  have hs : atomSpan ⟨12665,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12665,by decide⟩ = (⟨197399,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12665,by decide⟩ = (⟨2339753,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12665_0_0j0
  · exact n12665_0_0j1
  · exact n12665_0_0j2
  · exact n12665_0_0j3
  · exact n12665_0_0j4
  · exact n12665_0_0j5
  · exact n12665_0_0j6
  · exact n12665_0_0j7
  · exact n12665_0_0j8
  · exact n12665_0_0j9
  · exact n12665_0_0j10
private theorem n12666_0_0j0 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12666_0_0v (by simp) n12666_0_0t0
private theorem n12666_0_0j1 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12666_0_0v (by simp) n12666_0_0t1
private theorem n12666_0_0j2 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12666_0_0v (by simp) n12666_0_0t2
private theorem n12666_0_0j3 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12666_0_0v (by simp) n12666_0_0t3
private theorem n12666_0_0j5 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12666_0_0v (by simp) n12666_0_0t5
private theorem n12666_0_0j6 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12666_0_0v (fun _ => activeSpan142) n12666_0_0t6
private theorem n12666_0_0j7 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12666_0_0v (by simp) n12666_0_0t7
private theorem n12666_0_0j8 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12666_0_0v (by simp) n12666_0_0t8
private theorem n12666_0_0j9 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12666_0_0v (by simp) n12666_0_0t9
private theorem n12666_0_0j4 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12666_valid endpointValue12667_valid endpointPass12666_4
private theorem n12666_0_0j10 : SpanFeatureComponent (atomOwner ⟨12666,by decide⟩) 142 (⟨2339753,3276800,by decide,by decide⟩ : ℚ) (⟨7897357,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12666_valid endpointValue12667_valid endpointPass12666_10
theorem atomReplay12666 : Numerics.SpanFeatureBounds (atomOwner ⟨12666,by decide⟩) (atomSpan ⟨12666,by decide⟩) (atomLeft ⟨12666,by decide⟩) (atomRight ⟨12666,by decide⟩) := by
  have hs : atomSpan ⟨12666,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12666,by decide⟩ = (⟨2339753,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12666,by decide⟩ = (⟨7897357,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12666_0_0j0
  · exact n12666_0_0j1
  · exact n12666_0_0j2
  · exact n12666_0_0j3
  · exact n12666_0_0j4
  · exact n12666_0_0j5
  · exact n12666_0_0j6
  · exact n12666_0_0j7
  · exact n12666_0_0j8
  · exact n12666_0_0j9
  · exact n12666_0_0j10
private theorem n12667_0_0j0 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12667_0_0v (by simp) n12667_0_0t0
private theorem n12667_0_0j1 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12667_0_0v (by simp) n12667_0_0t1
private theorem n12667_0_0j2 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12667_0_0v (by simp) n12667_0_0t2
private theorem n12667_0_0j3 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12667_0_0v (by simp) n12667_0_0t3
private theorem n12667_0_0j5 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12667_0_0v (by simp) n12667_0_0t5
private theorem n12667_0_0j6 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12667_0_0v (fun _ => activeSpan142) n12667_0_0t6
private theorem n12667_0_0j7 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12667_0_0v (by simp) n12667_0_0t7
private theorem n12667_0_0j8 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12667_0_0v (by simp) n12667_0_0t8
private theorem n12667_0_0j9 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12667_0_0v (by simp) n12667_0_0t9
private theorem n12667_0_0j4 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12667_valid endpointValue12668_valid endpointPass12667_4
private theorem n12667_0_0j10 : SpanFeatureComponent (atomOwner ⟨12667,by decide⟩) 142 (⟨7897357,11059200,by decide,by decide⟩ : ℚ) (⟨63184249,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12667_valid endpointValue12668_valid endpointPass12667_10
theorem atomReplay12667 : Numerics.SpanFeatureBounds (atomOwner ⟨12667,by decide⟩) (atomSpan ⟨12667,by decide⟩) (atomLeft ⟨12667,by decide⟩) (atomRight ⟨12667,by decide⟩) := by
  have hs : atomSpan ⟨12667,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12667,by decide⟩ = (⟨7897357,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12667,by decide⟩ = (⟨63184249,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12667_0_0j0
  · exact n12667_0_0j1
  · exact n12667_0_0j2
  · exact n12667_0_0j3
  · exact n12667_0_0j4
  · exact n12667_0_0j5
  · exact n12667_0_0j6
  · exact n12667_0_0j7
  · exact n12667_0_0j8
  · exact n12667_0_0j9
  · exact n12667_0_0j10
private theorem n12668_0_0j0 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12668_0_0v (by simp) n12668_0_0t0
private theorem n12668_0_0j1 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12668_0_0v (by simp) n12668_0_0t1
private theorem n12668_0_0j2 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12668_0_0v (by simp) n12668_0_0t2
private theorem n12668_0_0j3 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12668_0_0v (by simp) n12668_0_0t3
private theorem n12668_0_0j5 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12668_0_0v (by simp) n12668_0_0t5
private theorem n12668_0_0j6 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12668_0_0v (fun _ => activeSpan142) n12668_0_0t6
private theorem n12668_0_0j7 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12668_0_0v (by simp) n12668_0_0t7
private theorem n12668_0_0j8 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12668_0_0v (by simp) n12668_0_0t8
private theorem n12668_0_0j9 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12668_0_0v (by simp) n12668_0_0t9
private theorem n12668_0_0j4 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12668_valid endpointValue12669_valid endpointPass12668_4
private theorem n12668_0_0j10 : SpanFeatureComponent (atomOwner ⟨12668,by decide⟩) 142 (⟨63184249,88473600,by decide,by decide⟩ : ℚ) (⟨4571,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12668_valid endpointValue12669_valid endpointPass12668_10
theorem atomReplay12668 : Numerics.SpanFeatureBounds (atomOwner ⟨12668,by decide⟩) (atomSpan ⟨12668,by decide⟩) (atomLeft ⟨12668,by decide⟩) (atomRight ⟨12668,by decide⟩) := by
  have hs : atomSpan ⟨12668,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12668,by decide⟩ = (⟨63184249,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12668,by decide⟩ = (⟨4571,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12668_0_0j0
  · exact n12668_0_0j1
  · exact n12668_0_0j2
  · exact n12668_0_0j3
  · exact n12668_0_0j4
  · exact n12668_0_0j5
  · exact n12668_0_0j6
  · exact n12668_0_0j7
  · exact n12668_0_0j8
  · exact n12668_0_0j9
  · exact n12668_0_0j10
private theorem n12669_0_0j0 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12669_0_0v (by simp) n12669_0_0t0
private theorem n12669_0_0j1 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12669_0_0v (by simp) n12669_0_0t1
private theorem n12669_0_0j2 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12669_0_0v (by simp) n12669_0_0t2
private theorem n12669_0_0j3 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12669_0_0v (by simp) n12669_0_0t3
private theorem n12669_0_0j5 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12669_0_0v (by simp) n12669_0_0t5
private theorem n12669_0_0j6 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12669_0_0v (fun _ => activeSpan142) n12669_0_0t6
private theorem n12669_0_0j7 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12669_0_0v (by simp) n12669_0_0t7
private theorem n12669_0_0j8 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12669_0_0v (by simp) n12669_0_0t8
private theorem n12669_0_0j9 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12669_0_0v (by simp) n12669_0_0t9
private theorem n12669_0_0j4 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12669_valid endpointValue12670_valid endpointPass12669_4
private theorem n12669_0_0j10 : SpanFeatureComponent (atomOwner ⟨12669,by decide⟩) 142 (⟨4571,6400,by decide,by decide⟩ : ℚ) (⟨12638923,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12669_valid endpointValue12670_valid endpointPass12669_10
theorem atomReplay12669 : Numerics.SpanFeatureBounds (atomOwner ⟨12669,by decide⟩) (atomSpan ⟨12669,by decide⟩) (atomLeft ⟨12669,by decide⟩) (atomRight ⟨12669,by decide⟩) := by
  have hs : atomSpan ⟨12669,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12669,by decide⟩ = (⟨4571,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12669,by decide⟩ = (⟨12638923,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12669_0_0j0
  · exact n12669_0_0j1
  · exact n12669_0_0j2
  · exact n12669_0_0j3
  · exact n12669_0_0j4
  · exact n12669_0_0j5
  · exact n12669_0_0j6
  · exact n12669_0_0j7
  · exact n12669_0_0j8
  · exact n12669_0_0j9
  · exact n12669_0_0j10
private theorem n12670_0_0j0 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12670_0_0v (by simp) n12670_0_0t0
private theorem n12670_0_0j1 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12670_0_0v (by simp) n12670_0_0t1
private theorem n12670_0_0j2 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12670_0_0v (by simp) n12670_0_0t2
private theorem n12670_0_0j3 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12670_0_0v (by simp) n12670_0_0t3
private theorem n12670_0_0j5 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12670_0_0v (by simp) n12670_0_0t5
private theorem n12670_0_0j6 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12670_0_0v (fun _ => activeSpan142) n12670_0_0t6
private theorem n12670_0_0j7 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12670_0_0v (by simp) n12670_0_0t7
private theorem n12670_0_0j8 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12670_0_0v (by simp) n12670_0_0t8
private theorem n12670_0_0j9 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12670_0_0v (by simp) n12670_0_0t9
private theorem n12670_0_0j4 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12670_valid endpointValue12671_valid endpointPass12670_4
private theorem n12670_0_0j10 : SpanFeatureComponent (atomOwner ⟨12670,by decide⟩) 142 (⟨12638923,17694720,by decide,by decide⟩ : ℚ) (⟨7899947,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12670_valid endpointValue12671_valid endpointPass12670_10
theorem atomReplay12670 : Numerics.SpanFeatureBounds (atomOwner ⟨12670,by decide⟩) (atomSpan ⟨12670,by decide⟩) (atomLeft ⟨12670,by decide⟩) (atomRight ⟨12670,by decide⟩) := by
  have hs : atomSpan ⟨12670,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12670,by decide⟩ = (⟨12638923,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12670,by decide⟩ = (⟨7899947,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12670_0_0j0
  · exact n12670_0_0j1
  · exact n12670_0_0j2
  · exact n12670_0_0j3
  · exact n12670_0_0j4
  · exact n12670_0_0j5
  · exact n12670_0_0j6
  · exact n12670_0_0j7
  · exact n12670_0_0j8
  · exact n12670_0_0j9
  · exact n12670_0_0j10
private theorem n12671_0_0j0 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12671_0_0v (by simp) n12671_0_0t0
private theorem n12671_0_0j1 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12671_0_0v (by simp) n12671_0_0t1
private theorem n12671_0_0j2 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12671_0_0v (by simp) n12671_0_0t2
private theorem n12671_0_0j3 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12671_0_0v (by simp) n12671_0_0t3
private theorem n12671_0_0j5 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12671_0_0v (by simp) n12671_0_0t5
private theorem n12671_0_0j6 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes142) n12671_0_0v (fun _ => activeSpan142) n12671_0_0t6
private theorem n12671_0_0j7 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12671_0_0v (by simp) n12671_0_0t7
private theorem n12671_0_0j8 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12671_0_0v (by simp) n12671_0_0t8
private theorem n12671_0_0j9 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12671_0_0v (by simp) n12671_0_0t9
private theorem n12671_0_0j4 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion157.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12671_valid endpointValue12672_valid endpointPass12671_4
private theorem n12671_0_0j10 : SpanFeatureComponent (atomOwner ⟨12671,by decide⟩) 142 (⟨7899947,11059200,by decide,by decide⟩ : ℚ) (⟨2340903,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion310.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12671_valid endpointValue12672_valid endpointPass12671_10
theorem atomReplay12671 : Numerics.SpanFeatureBounds (atomOwner ⟨12671,by decide⟩) (atomSpan ⟨12671,by decide⟩) (atomLeft ⟨12671,by decide⟩) (atomRight ⟨12671,by decide⟩) := by
  have hs : atomSpan ⟨12671,by decide⟩ = 142 := by decide +kernel
  have hl : atomLeft ⟨12671,by decide⟩ = (⟨7899947,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12671,by decide⟩ = (⟨2340903,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12671_0_0j0
  · exact n12671_0_0j1
  · exact n12671_0_0j2
  · exact n12671_0_0j3
  · exact n12671_0_0j4
  · exact n12671_0_0j5
  · exact n12671_0_0j6
  · exact n12671_0_0j7
  · exact n12671_0_0j8
  · exact n12671_0_0j9
  · exact n12671_0_0j10

theorem replayPart395 : CoversIndices AtomReplayed 12640 12672 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12640 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12640
  · intro h
    exact atomReplay12641
  · intro h
    exact atomReplay12642
  · intro h
    exact atomReplay12643
  · intro h
    exact atomReplay12644
  · intro h
    exact atomReplay12645
  · intro h
    exact atomReplay12646
  · intro h
    exact atomReplay12647
  · intro h
    exact atomReplay12648
  · intro h
    exact atomReplay12649
  · intro h
    exact atomReplay12650
  · intro h
    exact atomReplay12651
  · intro h
    exact atomReplay12652
  · intro h
    exact atomReplay12653
  · intro h
    exact atomReplay12654
  · intro h
    exact atomReplay12655
  · intro h
    exact atomReplay12656
  · intro h
    exact atomReplay12657
  · intro h
    exact atomReplay12658
  · intro h
    exact atomReplay12659
  · intro h
    exact atomReplay12660
  · intro h
    exact atomReplay12661
  · intro h
    exact atomReplay12662
  · intro h
    exact atomReplay12663
  · intro h
    exact atomReplay12664
  · intro h
    exact atomReplay12665
  · intro h
    exact atomReplay12666
  · intro h
    exact atomReplay12667
  · intro h
    exact atomReplay12668
  · intro h
    exact atomReplay12669
  · intro h
    exact atomReplay12670
  · intro h
    exact atomReplay12671
end Frankl.CertificateFeature
