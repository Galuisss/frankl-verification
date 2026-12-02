import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part259
import Frankl.CertificateFeatureReplay.Part257
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8288_0_0j0 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8288_0_0v (by simp) n8288_0_0t0
private theorem n8288_0_0j1 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8288_0_0v (by simp) n8288_0_0t1
private theorem n8288_0_0j2 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8288_0_0v (by simp) n8288_0_0t2
private theorem n8288_0_0j3 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8288_0_0v (by simp) n8288_0_0t3
private theorem n8288_0_0j5 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8288_0_0v (by simp) n8288_0_0t5
private theorem n8288_0_0j6 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8288_0_0v (fun _ => activeSpan133) n8288_0_0t6
private theorem n8288_0_0j7 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8288_0_0v (by simp) n8288_0_0t7
private theorem n8288_0_0j8 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8288_0_0v (by simp) n8288_0_0t8
private theorem n8288_0_0j9 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8288_0_0v (by simp) n8288_0_0t9
private theorem n8288_0_0j4 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8288_valid endpointValue8289_valid endpointPass8288_4
private theorem n8288_0_0j10 : SpanFeatureComponent (atomOwner ⟨8288,by decide⟩) 133 (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8288_valid endpointValue8289_valid endpointPass8288_10
theorem atomReplay8288 : Numerics.SpanFeatureBounds (atomOwner ⟨8288,by decide⟩) (atomSpan ⟨8288,by decide⟩) (atomLeft ⟨8288,by decide⟩) (atomRight ⟨8288,by decide⟩) := by
  have hs : atomSpan ⟨8288,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8288,by decide⟩ = (⟨30253054499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8288,by decide⟩ = (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8288_0_0j0
  · exact n8288_0_0j1
  · exact n8288_0_0j2
  · exact n8288_0_0j3
  · exact n8288_0_0j4
  · exact n8288_0_0j5
  · exact n8288_0_0j6
  · exact n8288_0_0j7
  · exact n8288_0_0j8
  · exact n8288_0_0j9
  · exact n8288_0_0j10
private theorem n8289_0_0j0 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8289_0_0v (by simp) n8289_0_0t0
private theorem n8289_0_0j1 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8289_0_0v (by simp) n8289_0_0t1
private theorem n8289_0_0j2 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8289_0_0v (by simp) n8289_0_0t2
private theorem n8289_0_0j3 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8289_0_0v (by simp) n8289_0_0t3
private theorem n8289_0_0j5 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8289_0_0v (by simp) n8289_0_0t5
private theorem n8289_0_0j6 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8289_0_0v (fun _ => activeSpan133) n8289_0_0t6
private theorem n8289_0_0j7 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8289_0_0v (by simp) n8289_0_0t7
private theorem n8289_0_0j8 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8289_0_0v (by simp) n8289_0_0t8
private theorem n8289_0_0j9 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8289_0_0v (by simp) n8289_0_0t9
private theorem n8289_0_0j4 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8289_valid endpointValue8290_valid endpointPass8289_4
private theorem n8289_0_0j10 : SpanFeatureComponent (atomOwner ⟨8289,by decide⟩) 133 (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8289_valid endpointValue8290_valid endpointPass8289_10
theorem atomReplay8289 : Numerics.SpanFeatureBounds (atomOwner ⟨8289,by decide⟩) (atomSpan ⟨8289,by decide⟩) (atomLeft ⟨8289,by decide⟩) (atomRight ⟨8289,by decide⟩) := by
  have hs : atomSpan ⟨8289,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8289,by decide⟩ = (⟨3781686581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8289,by decide⟩ = (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8289_0_0j0
  · exact n8289_0_0j1
  · exact n8289_0_0j2
  · exact n8289_0_0j3
  · exact n8289_0_0j4
  · exact n8289_0_0j5
  · exact n8289_0_0j6
  · exact n8289_0_0j7
  · exact n8289_0_0j8
  · exact n8289_0_0j9
  · exact n8289_0_0j10
private theorem n8290_0_0j0 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8290_0_0v (by simp) n8290_0_0t0
private theorem n8290_0_0j1 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8290_0_0v (by simp) n8290_0_0t1
private theorem n8290_0_0j2 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8290_0_0v (by simp) n8290_0_0t2
private theorem n8290_0_0j3 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8290_0_0v (by simp) n8290_0_0t3
private theorem n8290_0_0j5 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8290_0_0v (by simp) n8290_0_0t5
private theorem n8290_0_0j6 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8290_0_0v (fun _ => activeSpan133) n8290_0_0t6
private theorem n8290_0_0j7 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8290_0_0v (by simp) n8290_0_0t7
private theorem n8290_0_0j8 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8290_0_0v (by simp) n8290_0_0t8
private theorem n8290_0_0j9 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8290_0_0v (by simp) n8290_0_0t9
private theorem n8290_0_0j4 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8290_valid endpointValue8291_valid endpointPass8290_4
private theorem n8290_0_0j10 : SpanFeatureComponent (atomOwner ⟨8290,by decide⟩) 133 (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) (⟨59090563,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8290_valid endpointValue8291_valid endpointPass8290_10
theorem atomReplay8290 : Numerics.SpanFeatureBounds (atomOwner ⟨8290,by decide⟩) (atomSpan ⟨8290,by decide⟩) (atomLeft ⟨8290,by decide⟩) (atomRight ⟨8290,by decide⟩) := by
  have hs : atomSpan ⟨8290,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8290,by decide⟩ = (⟨1120515947,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8290,by decide⟩ = (⟨59090563,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8290_0_0j0
  · exact n8290_0_0j1
  · exact n8290_0_0j2
  · exact n8290_0_0j3
  · exact n8290_0_0j4
  · exact n8290_0_0j5
  · exact n8290_0_0j6
  · exact n8290_0_0j7
  · exact n8290_0_0j8
  · exact n8290_0_0j9
  · exact n8290_0_0j10
private theorem n8291_0_0j0 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8291_0_0v (by simp) n8291_0_0t0
private theorem n8291_0_0j1 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8291_0_0v (by simp) n8291_0_0t1
private theorem n8291_0_0j2 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8291_0_0v (by simp) n8291_0_0t2
private theorem n8291_0_0j3 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8291_0_0v (by simp) n8291_0_0t3
private theorem n8291_0_0j5 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8291_0_0v (by simp) n8291_0_0t5
private theorem n8291_0_0j6 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8291_0_0v (fun _ => activeSpan133) n8291_0_0t6
private theorem n8291_0_0j7 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8291_0_0v (by simp) n8291_0_0t7
private theorem n8291_0_0j8 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8291_0_0v (by simp) n8291_0_0t8
private theorem n8291_0_0j9 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8291_0_0v (by simp) n8291_0_0t9
private theorem n8291_0_0j4 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8291_valid endpointValue8292_valid endpointPass8291_4
private theorem n8291_0_0j10 : SpanFeatureComponent (atomOwner ⟨8291,by decide⟩) 133 (⟨59090563,88473600,by decide,by decide⟩ : ℚ) (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8291_valid endpointValue8292_valid endpointPass8291_10
theorem atomReplay8291 : Numerics.SpanFeatureBounds (atomOwner ⟨8291,by decide⟩) (atomSpan ⟨8291,by decide⟩) (atomLeft ⟨8291,by decide⟩) (atomRight ⟨8291,by decide⟩) := by
  have hs : atomSpan ⟨8291,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8291,by decide⟩ = (⟨59090563,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8291,by decide⟩ = (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8291_0_0j0
  · exact n8291_0_0j1
  · exact n8291_0_0j2
  · exact n8291_0_0j3
  · exact n8291_0_0j4
  · exact n8291_0_0j5
  · exact n8291_0_0j6
  · exact n8291_0_0j7
  · exact n8291_0_0j8
  · exact n8291_0_0j9
  · exact n8291_0_0j10
private theorem n8292_0_0j0 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8292_0_0v (by simp) n8292_0_0t0
private theorem n8292_0_0j1 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8292_0_0v (by simp) n8292_0_0t1
private theorem n8292_0_0j2 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8292_0_0v (by simp) n8292_0_0t2
private theorem n8292_0_0j3 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8292_0_0v (by simp) n8292_0_0t3
private theorem n8292_0_0j5 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8292_0_0v (by simp) n8292_0_0t5
private theorem n8292_0_0j6 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8292_0_0v (fun _ => activeSpan133) n8292_0_0t6
private theorem n8292_0_0j7 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8292_0_0v (by simp) n8292_0_0t7
private theorem n8292_0_0j8 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8292_0_0v (by simp) n8292_0_0t8
private theorem n8292_0_0j9 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8292_0_0v (by simp) n8292_0_0t9
private theorem n8292_0_0j4 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8292_valid endpointValue8293_valid endpointPass8292_4
private theorem n8292_0_0j10 : SpanFeatureComponent (atomOwner ⟨8292,by decide⟩) 133 (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) (⟨140070569,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8292_valid endpointValue8293_valid endpointPass8292_10
theorem atomReplay8292 : Numerics.SpanFeatureBounds (atomOwner ⟨8292,by decide⟩) (atomSpan ⟨8292,by decide⟩) (atomLeft ⟨8292,by decide⟩) (atomRight ⟨8292,by decide⟩) := by
  have hs : atomSpan ⟨8292,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8292,by decide⟩ = (⟨30254805703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8292,by decide⟩ = (⟨140070569,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8292_0_0j0
  · exact n8292_0_0j1
  · exact n8292_0_0j2
  · exact n8292_0_0j3
  · exact n8292_0_0j4
  · exact n8292_0_0j5
  · exact n8292_0_0j6
  · exact n8292_0_0j7
  · exact n8292_0_0j8
  · exact n8292_0_0j9
  · exact n8292_0_0j10
private theorem n8293_0_0j0 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8293_0_0v (by simp) n8293_0_0t0
private theorem n8293_0_0j1 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8293_0_0v (by simp) n8293_0_0t1
private theorem n8293_0_0j2 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8293_0_0v (by simp) n8293_0_0t2
private theorem n8293_0_0j3 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8293_0_0v (by simp) n8293_0_0t3
private theorem n8293_0_0j5 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8293_0_0v (by simp) n8293_0_0t5
private theorem n8293_0_0j6 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8293_0_0v (fun _ => activeSpan133) n8293_0_0t6
private theorem n8293_0_0j7 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8293_0_0v (by simp) n8293_0_0t7
private theorem n8293_0_0j8 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8293_0_0v (by simp) n8293_0_0t8
private theorem n8293_0_0j9 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8293_0_0v (by simp) n8293_0_0t9
private theorem n8293_0_0j4 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8293_valid endpointValue8294_valid endpointPass8293_4
private theorem n8293_0_0j10 : SpanFeatureComponent (atomOwner ⟨8293,by decide⟩) 133 (⟨140070569,209715200,by decide,by decide⟩ : ℚ) (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8293_valid endpointValue8294_valid endpointPass8293_10
theorem atomReplay8293 : Numerics.SpanFeatureBounds (atomOwner ⟨8293,by decide⟩) (atomSpan ⟨8293,by decide⟩) (atomLeft ⟨8293,by decide⟩) (atomRight ⟨8293,by decide⟩) := by
  have hs : atomSpan ⟨8293,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8293,by decide⟩ = (⟨140070569,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8293,by decide⟩ = (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8293_0_0j0
  · exact n8293_0_0j1
  · exact n8293_0_0j2
  · exact n8293_0_0j3
  · exact n8293_0_0j4
  · exact n8293_0_0j5
  · exact n8293_0_0j6
  · exact n8293_0_0j7
  · exact n8293_0_0j8
  · exact n8293_0_0j9
  · exact n8293_0_0j10
private theorem n8294_0_0j0 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8294_0_0v (by simp) n8294_0_0t0
private theorem n8294_0_0j1 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8294_0_0v (by simp) n8294_0_0t1
private theorem n8294_0_0j2 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8294_0_0v (by simp) n8294_0_0t2
private theorem n8294_0_0j3 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8294_0_0v (by simp) n8294_0_0t3
private theorem n8294_0_0j5 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8294_0_0v (by simp) n8294_0_0t5
private theorem n8294_0_0j6 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8294_0_0v (fun _ => activeSpan133) n8294_0_0t6
private theorem n8294_0_0j7 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8294_0_0v (by simp) n8294_0_0t7
private theorem n8294_0_0j8 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8294_0_0v (by simp) n8294_0_0t8
private theorem n8294_0_0j9 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8294_0_0v (by simp) n8294_0_0t9
private theorem n8294_0_0j4 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8294_valid endpointValue8295_valid endpointPass8294_4
private theorem n8294_0_0j10 : SpanFeatureComponent (atomOwner ⟨8294,by decide⟩) 133 (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) (⟨472751821,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8294_valid endpointValue8295_valid endpointPass8294_10
theorem atomReplay8294 : Numerics.SpanFeatureBounds (atomOwner ⟨8294,by decide⟩) (atomSpan ⟨8294,by decide⟩) (atomLeft ⟨8294,by decide⟩) (atomRight ⟨8294,by decide⟩) := by
  have hs : atomSpan ⟨8294,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8294,by decide⟩ = (⟨30255679853,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8294,by decide⟩ = (⟨472751821,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8294_0_0j0
  · exact n8294_0_0j1
  · exact n8294_0_0j2
  · exact n8294_0_0j3
  · exact n8294_0_0j4
  · exact n8294_0_0j5
  · exact n8294_0_0j6
  · exact n8294_0_0j7
  · exact n8294_0_0j8
  · exact n8294_0_0j9
  · exact n8294_0_0j10
private theorem n8295_0_0j0 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8295_0_0v (by simp) n8295_0_0t0
private theorem n8295_0_0j1 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8295_0_0v (by simp) n8295_0_0t1
private theorem n8295_0_0j2 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8295_0_0v (by simp) n8295_0_0t2
private theorem n8295_0_0j3 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8295_0_0v (by simp) n8295_0_0t3
private theorem n8295_0_0j5 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8295_0_0v (by simp) n8295_0_0t5
private theorem n8295_0_0j6 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8295_0_0v (fun _ => activeSpan133) n8295_0_0t6
private theorem n8295_0_0j7 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8295_0_0v (by simp) n8295_0_0t7
private theorem n8295_0_0j8 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8295_0_0v (by simp) n8295_0_0t8
private theorem n8295_0_0j9 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8295_0_0v (by simp) n8295_0_0t9
private theorem n8295_0_0j4 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8295_valid endpointValue8296_valid endpointPass8295_4
private theorem n8295_0_0j10 : SpanFeatureComponent (atomOwner ⟨8295,by decide⟩) 133 (⟨472751821,707788800,by decide,by decide⟩ : ℚ) (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8295_valid endpointValue8296_valid endpointPass8295_10
theorem atomReplay8295 : Numerics.SpanFeatureBounds (atomOwner ⟨8295,by decide⟩) (atomSpan ⟨8295,by decide⟩) (atomLeft ⟨8295,by decide⟩) (atomRight ⟨8295,by decide⟩) := by
  have hs : atomSpan ⟨8295,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8295,by decide⟩ = (⟨472751821,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8295,by decide⟩ = (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8295_0_0j0
  · exact n8295_0_0j1
  · exact n8295_0_0j2
  · exact n8295_0_0j3
  · exact n8295_0_0j4
  · exact n8295_0_0j5
  · exact n8295_0_0j6
  · exact n8295_0_0j7
  · exact n8295_0_0j8
  · exact n8295_0_0j9
  · exact n8295_0_0j10
private theorem n8296_0_0j0 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8296_0_0v (by simp) n8296_0_0t0
private theorem n8296_0_0j1 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8296_0_0v (by simp) n8296_0_0t1
private theorem n8296_0_0j2 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8296_0_0v (by simp) n8296_0_0t2
private theorem n8296_0_0j3 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8296_0_0v (by simp) n8296_0_0t3
private theorem n8296_0_0j5 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8296_0_0v (by simp) n8296_0_0t5
private theorem n8296_0_0j6 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8296_0_0v (fun _ => activeSpan133) n8296_0_0t6
private theorem n8296_0_0j7 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8296_0_0v (by simp) n8296_0_0t7
private theorem n8296_0_0j8 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8296_0_0v (by simp) n8296_0_0t8
private theorem n8296_0_0j9 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8296_0_0v (by simp) n8296_0_0t9
private theorem n8296_0_0j4 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8296_valid endpointValue8297_valid endpointPass8296_4
private theorem n8296_0_0j10 : SpanFeatureComponent (atomOwner ⟨8296,by decide⟩) 133 (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8296_valid endpointValue8297_valid endpointPass8296_10
theorem atomReplay8296 : Numerics.SpanFeatureBounds (atomOwner ⟨8296,by decide⟩) (atomSpan ⟨8296,by decide⟩) (atomLeft ⟨8296,by decide⟩) (atomRight ⟨8296,by decide⟩) := by
  have hs : atomSpan ⟨8296,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8296,by decide⟩ = (⟨1120613073,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8296,by decide⟩ = (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8296_0_0j0
  · exact n8296_0_0j1
  · exact n8296_0_0j2
  · exact n8296_0_0j3
  · exact n8296_0_0j4
  · exact n8296_0_0j5
  · exact n8296_0_0j6
  · exact n8296_0_0j7
  · exact n8296_0_0j8
  · exact n8296_0_0j9
  · exact n8296_0_0j10
private theorem n8297_0_0j0 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8297_0_0v (by simp) n8297_0_0t0
private theorem n8297_0_0j1 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8297_0_0v (by simp) n8297_0_0t1
private theorem n8297_0_0j2 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8297_0_0v (by simp) n8297_0_0t2
private theorem n8297_0_0j3 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8297_0_0v (by simp) n8297_0_0t3
private theorem n8297_0_0j5 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8297_0_0v (by simp) n8297_0_0t5
private theorem n8297_0_0j6 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8297_0_0v (fun _ => activeSpan133) n8297_0_0t6
private theorem n8297_0_0j7 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8297_0_0v (by simp) n8297_0_0t7
private theorem n8297_0_0j8 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8297_0_0v (by simp) n8297_0_0t8
private theorem n8297_0_0j9 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8297_0_0v (by simp) n8297_0_0t9
private theorem n8297_0_0j4 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8297_valid endpointValue8298_valid endpointPass8297_4
private theorem n8297_0_0j10 : SpanFeatureComponent (atomOwner ⟨8297,by decide⟩) 133 (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8297_valid endpointValue8298_valid endpointPass8297_10
theorem atomReplay8297 : Numerics.SpanFeatureBounds (atomOwner ⟨8297,by decide⟩) (atomSpan ⟨8297,by decide⟩) (atomLeft ⟨8297,by decide⟩) (atomRight ⟨8297,by decide⟩) := by
  have hs : atomSpan ⟨8297,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8297,by decide⟩ = (⟨3782123641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8297,by decide⟩ = (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8297_0_0j0
  · exact n8297_0_0j1
  · exact n8297_0_0j2
  · exact n8297_0_0j3
  · exact n8297_0_0j4
  · exact n8297_0_0j5
  · exact n8297_0_0j6
  · exact n8297_0_0j7
  · exact n8297_0_0j8
  · exact n8297_0_0j9
  · exact n8297_0_0j10
private theorem n8298_0_0j0 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8298_0_0v (by simp) n8298_0_0t0
private theorem n8298_0_0j1 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8298_0_0v (by simp) n8298_0_0t1
private theorem n8298_0_0j2 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8298_0_0v (by simp) n8298_0_0t2
private theorem n8298_0_0j3 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8298_0_0v (by simp) n8298_0_0t3
private theorem n8298_0_0j5 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8298_0_0v (by simp) n8298_0_0t5
private theorem n8298_0_0j6 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8298_0_0v (fun _ => activeSpan133) n8298_0_0t6
private theorem n8298_0_0j7 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8298_0_0v (by simp) n8298_0_0t7
private theorem n8298_0_0j8 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8298_0_0v (by simp) n8298_0_0t8
private theorem n8298_0_0j9 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8298_0_0v (by simp) n8298_0_0t9
private theorem n8298_0_0j4 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8298_valid endpointValue8299_valid endpointPass8298_4
private theorem n8298_0_0j10 : SpanFeatureComponent (atomOwner ⟨8298,by decide⟩) 133 (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) (⟨273599,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8298_valid endpointValue8299_valid endpointPass8298_10
theorem atomReplay8298 : Numerics.SpanFeatureBounds (atomOwner ⟨8298,by decide⟩) (atomSpan ⟨8298,by decide⟩) (atomLeft ⟨8298,by decide⟩) (atomRight ⟨8298,by decide⟩) := by
  have hs : atomSpan ⟨8298,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8298,by decide⟩ = (⟨30257425009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8298,by decide⟩ = (⟨273599,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8298_0_0j0
  · exact n8298_0_0j1
  · exact n8298_0_0j2
  · exact n8298_0_0j3
  · exact n8298_0_0j4
  · exact n8298_0_0j5
  · exact n8298_0_0j6
  · exact n8298_0_0j7
  · exact n8298_0_0j8
  · exact n8298_0_0j9
  · exact n8298_0_0j10
private theorem n8299_0_0j0 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8299_0_0v (by simp) n8299_0_0t0
private theorem n8299_0_0j1 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8299_0_0v (by simp) n8299_0_0t1
private theorem n8299_0_0j2 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8299_0_0v (by simp) n8299_0_0t2
private theorem n8299_0_0j3 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8299_0_0v (by simp) n8299_0_0t3
private theorem n8299_0_0j5 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8299_0_0v (by simp) n8299_0_0t5
private theorem n8299_0_0j6 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8299_0_0v (fun _ => activeSpan133) n8299_0_0t6
private theorem n8299_0_0j7 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8299_0_0v (by simp) n8299_0_0t7
private theorem n8299_0_0j8 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8299_0_0v (by simp) n8299_0_0t8
private theorem n8299_0_0j9 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8299_0_0v (by simp) n8299_0_0t9
private theorem n8299_0_0j4 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8299_valid endpointValue8300_valid endpointPass8299_4
private theorem n8299_0_0j10 : SpanFeatureComponent (atomOwner ⟨8299,by decide⟩) 133 (⟨273599,409600,by decide,by decide⟩ : ℚ) (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8299_valid endpointValue8300_valid endpointPass8299_10
theorem atomReplay8299 : Numerics.SpanFeatureBounds (atomOwner ⟨8299,by decide⟩) (atomSpan ⟨8299,by decide⟩) (atomLeft ⟨8299,by decide⟩) (atomRight ⟨8299,by decide⟩) := by
  have hs : atomSpan ⟨8299,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8299,by decide⟩ = (⟨273599,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8299,by decide⟩ = (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8299_0_0j0
  · exact n8299_0_0j1
  · exact n8299_0_0j2
  · exact n8299_0_0j3
  · exact n8299_0_0j4
  · exact n8299_0_0j5
  · exact n8299_0_0j6
  · exact n8299_0_0j7
  · exact n8299_0_0j8
  · exact n8299_0_0j9
  · exact n8299_0_0j10
private theorem n8300_0_0j0 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8300_0_0v (by simp) n8300_0_0t0
private theorem n8300_0_0j1 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8300_0_0v (by simp) n8300_0_0t1
private theorem n8300_0_0j2 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8300_0_0v (by simp) n8300_0_0t2
private theorem n8300_0_0j3 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8300_0_0v (by simp) n8300_0_0t3
private theorem n8300_0_0j5 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8300_0_0v (by simp) n8300_0_0t5
private theorem n8300_0_0j6 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8300_0_0v (fun _ => activeSpan133) n8300_0_0t6
private theorem n8300_0_0j7 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8300_0_0v (by simp) n8300_0_0t7
private theorem n8300_0_0j8 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8300_0_0v (by simp) n8300_0_0t8
private theorem n8300_0_0j9 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8300_0_0v (by simp) n8300_0_0t9
private theorem n8300_0_0j4 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8300_valid endpointValue8301_valid endpointPass8300_4
private theorem n8300_0_0j10 : SpanFeatureComponent (atomOwner ⟨8300,by decide⟩) 133 (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8300_valid endpointValue8301_valid endpointPass8300_10
theorem atomReplay8300 : Numerics.SpanFeatureBounds (atomOwner ⟨8300,by decide⟩) (atomSpan ⟨8300,by decide⟩) (atomLeft ⟨8300,by decide⟩) (atomRight ⟨8300,by decide⟩) := by
  have hs : atomSpan ⟨8300,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8300,by decide⟩ = (⟨30258295919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8300,by decide⟩ = (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8300_0_0j0
  · exact n8300_0_0j1
  · exact n8300_0_0j2
  · exact n8300_0_0j3
  · exact n8300_0_0j4
  · exact n8300_0_0j5
  · exact n8300_0_0j6
  · exact n8300_0_0j7
  · exact n8300_0_0j8
  · exact n8300_0_0j9
  · exact n8300_0_0j10
private theorem n8301_0_0j0 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8301_0_0v (by simp) n8301_0_0t0
private theorem n8301_0_0j1 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8301_0_0v (by simp) n8301_0_0t1
private theorem n8301_0_0j2 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8301_0_0v (by simp) n8301_0_0t2
private theorem n8301_0_0j3 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8301_0_0v (by simp) n8301_0_0t3
private theorem n8301_0_0j5 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8301_0_0v (by simp) n8301_0_0t5
private theorem n8301_0_0j6 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8301_0_0v (fun _ => activeSpan133) n8301_0_0t6
private theorem n8301_0_0j7 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8301_0_0v (by simp) n8301_0_0t7
private theorem n8301_0_0j8 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8301_0_0v (by simp) n8301_0_0t8
private theorem n8301_0_0j9 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8301_0_0v (by simp) n8301_0_0t9
private theorem n8301_0_0j4 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8301_valid endpointValue8302_valid endpointPass8301_4
private theorem n8301_0_0j10 : SpanFeatureComponent (atomOwner ⟨8301,by decide⟩) 133 (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8301_valid endpointValue8302_valid endpointPass8301_10
theorem atomReplay8301 : Numerics.SpanFeatureBounds (atomOwner ⟨8301,by decide⟩) (atomSpan ⟨8301,by decide⟩) (atomLeft ⟨8301,by decide⟩) (atomRight ⟨8301,by decide⟩) := by
  have hs : atomSpan ⟨8301,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8301,by decide⟩ = (⟨3782341367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8301,by decide⟩ = (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8301_0_0j0
  · exact n8301_0_0j1
  · exact n8301_0_0j2
  · exact n8301_0_0j3
  · exact n8301_0_0j4
  · exact n8301_0_0j5
  · exact n8301_0_0j6
  · exact n8301_0_0j7
  · exact n8301_0_0j8
  · exact n8301_0_0j9
  · exact n8301_0_0j10
private theorem n8302_0_0j0 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8302_0_0v (by simp) n8302_0_0t0
private theorem n8302_0_0j1 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8302_0_0v (by simp) n8302_0_0t1
private theorem n8302_0_0j2 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8302_0_0v (by simp) n8302_0_0t2
private theorem n8302_0_0j3 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8302_0_0v (by simp) n8302_0_0t3
private theorem n8302_0_0j5 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8302_0_0v (by simp) n8302_0_0t5
private theorem n8302_0_0j6 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8302_0_0v (fun _ => activeSpan133) n8302_0_0t6
private theorem n8302_0_0j7 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8302_0_0v (by simp) n8302_0_0t7
private theorem n8302_0_0j8 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8302_0_0v (by simp) n8302_0_0t8
private theorem n8302_0_0j9 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8302_0_0v (by simp) n8302_0_0t9
private theorem n8302_0_0j4 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8302_valid endpointValue8303_valid endpointPass8302_4
private theorem n8302_0_0j10 : SpanFeatureComponent (atomOwner ⟨8302,by decide⟩) 133 (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) (⟨472806251,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8302_valid endpointValue8303_valid endpointPass8302_10
theorem atomReplay8302 : Numerics.SpanFeatureBounds (atomOwner ⟨8302,by decide⟩) (atomSpan ⟨8302,by decide⟩) (atomLeft ⟨8302,by decide⟩) (atomRight ⟨8302,by decide⟩) := by
  have hs : atomSpan ⟨8302,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8302,by decide⟩ = (⟨1120709839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8302,by decide⟩ = (⟨472806251,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8302_0_0j0
  · exact n8302_0_0j1
  · exact n8302_0_0j2
  · exact n8302_0_0j3
  · exact n8302_0_0j4
  · exact n8302_0_0j5
  · exact n8302_0_0j6
  · exact n8302_0_0j7
  · exact n8302_0_0j8
  · exact n8302_0_0j9
  · exact n8302_0_0j10
private theorem n8303_0_0j0 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8303_0_0v (by simp) n8303_0_0t0
private theorem n8303_0_0j1 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8303_0_0v (by simp) n8303_0_0t1
private theorem n8303_0_0j2 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8303_0_0v (by simp) n8303_0_0t2
private theorem n8303_0_0j3 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8303_0_0v (by simp) n8303_0_0t3
private theorem n8303_0_0j5 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8303_0_0v (by simp) n8303_0_0t5
private theorem n8303_0_0j6 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8303_0_0v (fun _ => activeSpan133) n8303_0_0t6
private theorem n8303_0_0j7 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8303_0_0v (by simp) n8303_0_0t7
private theorem n8303_0_0j8 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8303_0_0v (by simp) n8303_0_0t8
private theorem n8303_0_0j9 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8303_0_0v (by simp) n8303_0_0t9
private theorem n8303_0_0j4 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8303_valid endpointValue8304_valid endpointPass8303_4
private theorem n8303_0_0j10 : SpanFeatureComponent (atomOwner ⟨8303,by decide⟩) 133 (⟨472806251,707788800,by decide,by decide⟩ : ℚ) (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8303_valid endpointValue8304_valid endpointPass8303_10
theorem atomReplay8303 : Numerics.SpanFeatureBounds (atomOwner ⟨8303,by decide⟩) (atomSpan ⟨8303,by decide⟩) (atomLeft ⟨8303,by decide⟩) (atomRight ⟨8303,by decide⟩) := by
  have hs : atomSpan ⟨8303,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8303,by decide⟩ = (⟨472806251,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8303,by decide⟩ = (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8303_0_0j0
  · exact n8303_0_0j1
  · exact n8303_0_0j2
  · exact n8303_0_0j3
  · exact n8303_0_0j4
  · exact n8303_0_0j5
  · exact n8303_0_0j6
  · exact n8303_0_0j7
  · exact n8303_0_0j8
  · exact n8303_0_0j9
  · exact n8303_0_0j10
private theorem n8304_0_0j0 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8304_0_0v (by simp) n8304_0_0t0
private theorem n8304_0_0j1 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8304_0_0v (by simp) n8304_0_0t1
private theorem n8304_0_0j2 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8304_0_0v (by simp) n8304_0_0t2
private theorem n8304_0_0j3 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8304_0_0v (by simp) n8304_0_0t3
private theorem n8304_0_0j5 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8304_0_0v (by simp) n8304_0_0t5
private theorem n8304_0_0j6 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8304_0_0v (fun _ => activeSpan133) n8304_0_0t6
private theorem n8304_0_0j7 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8304_0_0v (by simp) n8304_0_0t7
private theorem n8304_0_0j8 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8304_0_0v (by simp) n8304_0_0t8
private theorem n8304_0_0j9 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8304_0_0v (by simp) n8304_0_0t9
private theorem n8304_0_0j4 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8304_valid endpointValue8305_valid endpointPass8304_4
private theorem n8304_0_0j10 : SpanFeatureComponent (atomOwner ⟨8304,by decide⟩) 133 (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) (⟨140094759,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8304_valid endpointValue8305_valid endpointPass8304_10
theorem atomReplay8304 : Numerics.SpanFeatureBounds (atomOwner ⟨8304,by decide⟩) (atomSpan ⟨8304,by decide⟩) (atomLeft ⟨8304,by decide⟩) (atomRight ⟨8304,by decide⟩) := by
  have hs : atomSpan ⟨8304,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8304,by decide⟩ = (⟨30260034163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8304,by decide⟩ = (⟨140094759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8304_0_0j0
  · exact n8304_0_0j1
  · exact n8304_0_0j2
  · exact n8304_0_0j3
  · exact n8304_0_0j4
  · exact n8304_0_0j5
  · exact n8304_0_0j6
  · exact n8304_0_0j7
  · exact n8304_0_0j8
  · exact n8304_0_0j9
  · exact n8304_0_0j10
private theorem n8305_0_0j0 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8305_0_0v (by simp) n8305_0_0t0
private theorem n8305_0_0j1 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8305_0_0v (by simp) n8305_0_0t1
private theorem n8305_0_0j2 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8305_0_0v (by simp) n8305_0_0t2
private theorem n8305_0_0j3 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8305_0_0v (by simp) n8305_0_0t3
private theorem n8305_0_0j5 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8305_0_0v (by simp) n8305_0_0t5
private theorem n8305_0_0j6 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8305_0_0v (fun _ => activeSpan133) n8305_0_0t6
private theorem n8305_0_0j7 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8305_0_0v (by simp) n8305_0_0t7
private theorem n8305_0_0j8 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8305_0_0v (by simp) n8305_0_0t8
private theorem n8305_0_0j9 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8305_0_0v (by simp) n8305_0_0t9
private theorem n8305_0_0j4 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8305_valid endpointValue8306_valid endpointPass8305_4
private theorem n8305_0_0j10 : SpanFeatureComponent (atomOwner ⟨8305,by decide⟩) 133 (⟨140094759,209715200,by decide,by decide⟩ : ℚ) (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8305_valid endpointValue8306_valid endpointPass8305_10
theorem atomReplay8305 : Numerics.SpanFeatureBounds (atomOwner ⟨8305,by decide⟩) (atomSpan ⟨8305,by decide⟩) (atomLeft ⟨8305,by decide⟩) (atomRight ⟨8305,by decide⟩) := by
  have hs : atomSpan ⟨8305,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8305,by decide⟩ = (⟨140094759,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8305,by decide⟩ = (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8305_0_0j0
  · exact n8305_0_0j1
  · exact n8305_0_0j2
  · exact n8305_0_0j3
  · exact n8305_0_0j4
  · exact n8305_0_0j5
  · exact n8305_0_0j6
  · exact n8305_0_0j7
  · exact n8305_0_0j8
  · exact n8305_0_0j9
  · exact n8305_0_0j10
private theorem n8306_0_0j0 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8306_0_0v (by simp) n8306_0_0t0
private theorem n8306_0_0j1 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8306_0_0v (by simp) n8306_0_0t1
private theorem n8306_0_0j2 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8306_0_0v (by simp) n8306_0_0t2
private theorem n8306_0_0j3 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8306_0_0v (by simp) n8306_0_0t3
private theorem n8306_0_0j5 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8306_0_0v (by simp) n8306_0_0t5
private theorem n8306_0_0j6 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8306_0_0v (fun _ => activeSpan133) n8306_0_0t6
private theorem n8306_0_0j7 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8306_0_0v (by simp) n8306_0_0t7
private theorem n8306_0_0j8 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8306_0_0v (by simp) n8306_0_0t8
private theorem n8306_0_0j9 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8306_0_0v (by simp) n8306_0_0t9
private theorem n8306_0_0j4 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8306_valid endpointValue8307_valid endpointPass8306_4
private theorem n8306_0_0j10 : SpanFeatureComponent (atomOwner ⟨8306,by decide⟩) 133 (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) (⟨59104169,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8306_valid endpointValue8307_valid endpointPass8306_10
theorem atomReplay8306 : Numerics.SpanFeatureBounds (atomOwner ⟨8306,by decide⟩) (atomSpan ⟨8306,by decide⟩) (atomLeft ⟨8306,by decide⟩) (atomRight ⟨8306,by decide⟩) := by
  have hs : atomSpan ⟨8306,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8306,by decide⟩ = (⟨30260901401,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8306,by decide⟩ = (⟨59104169,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8306_0_0j0
  · exact n8306_0_0j1
  · exact n8306_0_0j2
  · exact n8306_0_0j3
  · exact n8306_0_0j4
  · exact n8306_0_0j5
  · exact n8306_0_0j6
  · exact n8306_0_0j7
  · exact n8306_0_0j8
  · exact n8306_0_0j9
  · exact n8306_0_0j10
private theorem n8307_0_0j0 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8307_0_0v (by simp) n8307_0_0t0
private theorem n8307_0_0j1 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8307_0_0v (by simp) n8307_0_0t1
private theorem n8307_0_0j2 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8307_0_0v (by simp) n8307_0_0t2
private theorem n8307_0_0j3 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8307_0_0v (by simp) n8307_0_0t3
private theorem n8307_0_0j5 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8307_0_0v (by simp) n8307_0_0t5
private theorem n8307_0_0j6 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8307_0_0v (fun _ => activeSpan133) n8307_0_0t6
private theorem n8307_0_0j7 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8307_0_0v (by simp) n8307_0_0t7
private theorem n8307_0_0j8 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8307_0_0v (by simp) n8307_0_0t8
private theorem n8307_0_0j9 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8307_0_0v (by simp) n8307_0_0t9
private theorem n8307_0_0j4 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8307_valid endpointValue8308_valid endpointPass8307_4
private theorem n8307_0_0j10 : SpanFeatureComponent (atomOwner ⟨8307,by decide⟩) 133 (⟨59104169,88473600,by decide,by decide⟩ : ℚ) (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8307_valid endpointValue8308_valid endpointPass8307_10
theorem atomReplay8307 : Numerics.SpanFeatureBounds (atomOwner ⟨8307,by decide⟩) (atomSpan ⟨8307,by decide⟩) (atomLeft ⟨8307,by decide⟩) (atomRight ⟨8307,by decide⟩) := by
  have hs : atomSpan ⟨8307,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8307,by decide⟩ = (⟨59104169,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8307,by decide⟩ = (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8307_0_0j0
  · exact n8307_0_0j1
  · exact n8307_0_0j2
  · exact n8307_0_0j3
  · exact n8307_0_0j4
  · exact n8307_0_0j5
  · exact n8307_0_0j6
  · exact n8307_0_0j7
  · exact n8307_0_0j8
  · exact n8307_0_0j9
  · exact n8307_0_0j10
private theorem n8308_0_0j0 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8308_0_0v (by simp) n8308_0_0t0
private theorem n8308_0_0j1 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8308_0_0v (by simp) n8308_0_0t1
private theorem n8308_0_0j2 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8308_0_0v (by simp) n8308_0_0t2
private theorem n8308_0_0j3 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8308_0_0v (by simp) n8308_0_0t3
private theorem n8308_0_0j5 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8308_0_0v (by simp) n8308_0_0t5
private theorem n8308_0_0j6 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8308_0_0v (fun _ => activeSpan133) n8308_0_0t6
private theorem n8308_0_0j7 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8308_0_0v (by simp) n8308_0_0t7
private theorem n8308_0_0j8 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8308_0_0v (by simp) n8308_0_0t8
private theorem n8308_0_0j9 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8308_0_0v (by simp) n8308_0_0t9
private theorem n8308_0_0j4 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8308_valid endpointValue8309_valid endpointPass8308_4
private theorem n8308_0_0j10 : SpanFeatureComponent (atomOwner ⟨8308,by decide⟩) 133 (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8308_valid endpointValue8309_valid endpointPass8308_10
theorem atomReplay8308 : Numerics.SpanFeatureBounds (atomOwner ⟨8308,by decide⟩) (atomSpan ⟨8308,by decide⟩) (atomLeft ⟨8308,by decide⟩) (atomRight ⟨8308,by decide⟩) := by
  have hs : atomSpan ⟨8308,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8308,by decide⟩ = (⟨1120806197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8308,by decide⟩ = (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8308_0_0j0
  · exact n8308_0_0j1
  · exact n8308_0_0j2
  · exact n8308_0_0j3
  · exact n8308_0_0j4
  · exact n8308_0_0j5
  · exact n8308_0_0j6
  · exact n8308_0_0j7
  · exact n8308_0_0j8
  · exact n8308_0_0j9
  · exact n8308_0_0j10
private theorem n8309_0_0j0 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8309_0_0v (by simp) n8309_0_0t0
private theorem n8309_0_0j1 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8309_0_0v (by simp) n8309_0_0t1
private theorem n8309_0_0j2 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8309_0_0v (by simp) n8309_0_0t2
private theorem n8309_0_0j3 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8309_0_0v (by simp) n8309_0_0t3
private theorem n8309_0_0j5 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8309_0_0v (by simp) n8309_0_0t5
private theorem n8309_0_0j6 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8309_0_0v (fun _ => activeSpan133) n8309_0_0t6
private theorem n8309_0_0j7 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8309_0_0v (by simp) n8309_0_0t7
private theorem n8309_0_0j8 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8309_0_0v (by simp) n8309_0_0t8
private theorem n8309_0_0j9 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8309_0_0v (by simp) n8309_0_0t9
private theorem n8309_0_0j4 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8309_valid endpointValue8310_valid endpointPass8309_4
private theorem n8309_0_0j10 : SpanFeatureComponent (atomOwner ⟨8309,by decide⟩) 133 (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8309_valid endpointValue8310_valid endpointPass8309_10
theorem atomReplay8309 : Numerics.SpanFeatureBounds (atomOwner ⟨8309,by decide⟩) (atomSpan ⟨8309,by decide⟩) (atomLeft ⟨8309,by decide⟩) (atomRight ⟨8309,by decide⟩) := by
  have hs : atomSpan ⟨8309,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8309,by decide⟩ = (⟨3782774971,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8309,by decide⟩ = (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8309_0_0j0
  · exact n8309_0_0j1
  · exact n8309_0_0j2
  · exact n8309_0_0j3
  · exact n8309_0_0j4
  · exact n8309_0_0j5
  · exact n8309_0_0j6
  · exact n8309_0_0j7
  · exact n8309_0_0j8
  · exact n8309_0_0j9
  · exact n8309_0_0j10
private theorem n8310_0_0j0 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8310_0_0v (by simp) n8310_0_0t0
private theorem n8310_0_0j1 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8310_0_0v (by simp) n8310_0_0t1
private theorem n8310_0_0j2 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8310_0_0v (by simp) n8310_0_0t2
private theorem n8310_0_0j3 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8310_0_0v (by simp) n8310_0_0t3
private theorem n8310_0_0j5 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8310_0_0v (by simp) n8310_0_0t5
private theorem n8310_0_0j6 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8310_0_0v (fun _ => activeSpan133) n8310_0_0t6
private theorem n8310_0_0j7 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8310_0_0v (by simp) n8310_0_0t7
private theorem n8310_0_0j8 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8310_0_0v (by simp) n8310_0_0t8
private theorem n8310_0_0j9 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8310_0_0v (by simp) n8310_0_0t9
private theorem n8310_0_0j4 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8310_valid endpointValue8311_valid endpointPass8310_4
private theorem n8310_0_0j10 : SpanFeatureComponent (atomOwner ⟨8310,by decide⟩) 133 (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) (⟨17513347,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8310_valid endpointValue8311_valid endpointPass8310_10
theorem atomReplay8310 : Numerics.SpanFeatureBounds (atomOwner ⟨8310,by decide⟩) (atomSpan ⟨8310,by decide⟩) (atomLeft ⟨8310,by decide⟩) (atomRight ⟨8310,by decide⟩) := by
  have hs : atomSpan ⟨8310,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8310,by decide⟩ = (⟨30262631869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8310,by decide⟩ = (⟨17513347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8310_0_0j0
  · exact n8310_0_0j1
  · exact n8310_0_0j2
  · exact n8310_0_0j3
  · exact n8310_0_0j4
  · exact n8310_0_0j5
  · exact n8310_0_0j6
  · exact n8310_0_0j7
  · exact n8310_0_0j8
  · exact n8310_0_0j9
  · exact n8310_0_0j10
private theorem n8311_0_0j0 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8311_0_0v (by simp) n8311_0_0t0
private theorem n8311_0_0j1 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8311_0_0v (by simp) n8311_0_0t1
private theorem n8311_0_0j2 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8311_0_0v (by simp) n8311_0_0t2
private theorem n8311_0_0j3 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8311_0_0v (by simp) n8311_0_0t3
private theorem n8311_0_0j5 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8311_0_0v (by simp) n8311_0_0t5
private theorem n8311_0_0j6 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8311_0_0v (fun _ => activeSpan133) n8311_0_0t6
private theorem n8311_0_0j7 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8311_0_0v (by simp) n8311_0_0t7
private theorem n8311_0_0j8 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8311_0_0v (by simp) n8311_0_0t8
private theorem n8311_0_0j9 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8311_0_0v (by simp) n8311_0_0t9
private theorem n8311_0_0j4 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8311_valid endpointValue8312_valid endpointPass8311_4
private theorem n8311_0_0j10 : SpanFeatureComponent (atomOwner ⟨8311,by decide⟩) 133 (⟨17513347,26214400,by decide,by decide⟩ : ℚ) (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8311_valid endpointValue8312_valid endpointPass8311_10
theorem atomReplay8311 : Numerics.SpanFeatureBounds (atomOwner ⟨8311,by decide⟩) (atomSpan ⟨8311,by decide⟩) (atomLeft ⟨8311,by decide⟩) (atomRight ⟨8311,by decide⟩) := by
  have hs : atomSpan ⟨8311,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8311,by decide⟩ = (⟨17513347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8311,by decide⟩ = (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8311_0_0j0
  · exact n8311_0_0j1
  · exact n8311_0_0j2
  · exact n8311_0_0j3
  · exact n8311_0_0j4
  · exact n8311_0_0j5
  · exact n8311_0_0j6
  · exact n8311_0_0j7
  · exact n8311_0_0j8
  · exact n8311_0_0j9
  · exact n8311_0_0j10
private theorem n8312_0_0j0 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8312_0_0v (by simp) n8312_0_0t0
private theorem n8312_0_0j1 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8312_0_0v (by simp) n8312_0_0t1
private theorem n8312_0_0j2 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8312_0_0v (by simp) n8312_0_0t2
private theorem n8312_0_0j3 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8312_0_0v (by simp) n8312_0_0t3
private theorem n8312_0_0j5 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8312_0_0v (by simp) n8312_0_0t5
private theorem n8312_0_0j6 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8312_0_0v (fun _ => activeSpan133) n8312_0_0t6
private theorem n8312_0_0j7 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8312_0_0v (by simp) n8312_0_0t7
private theorem n8312_0_0j8 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8312_0_0v (by simp) n8312_0_0t8
private theorem n8312_0_0j9 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8312_0_0v (by simp) n8312_0_0t9
private theorem n8312_0_0j4 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8312_valid endpointValue8313_valid endpointPass8312_4
private theorem n8312_0_0j10 : SpanFeatureComponent (atomOwner ⟨8312,by decide⟩) 133 (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8312_valid endpointValue8313_valid endpointPass8312_10
theorem atomReplay8312 : Numerics.SpanFeatureBounds (atomOwner ⟨8312,by decide⟩) (atomSpan ⟨8312,by decide⟩) (atomLeft ⟨8312,by decide⟩) (atomRight ⟨8312,by decide⟩) := by
  have hs : atomSpan ⟨8312,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8312,by decide⟩ = (⟨30263495003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8312,by decide⟩ = (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8312_0_0j0
  · exact n8312_0_0j1
  · exact n8312_0_0j2
  · exact n8312_0_0j3
  · exact n8312_0_0j4
  · exact n8312_0_0j5
  · exact n8312_0_0j6
  · exact n8312_0_0j7
  · exact n8312_0_0j8
  · exact n8312_0_0j9
  · exact n8312_0_0j10
private theorem n8313_0_0j0 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8313_0_0v (by simp) n8313_0_0t0
private theorem n8313_0_0j1 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8313_0_0v (by simp) n8313_0_0t1
private theorem n8313_0_0j2 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8313_0_0v (by simp) n8313_0_0t2
private theorem n8313_0_0j3 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8313_0_0v (by simp) n8313_0_0t3
private theorem n8313_0_0j5 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8313_0_0v (by simp) n8313_0_0t5
private theorem n8313_0_0j6 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8313_0_0v (fun _ => activeSpan133) n8313_0_0t6
private theorem n8313_0_0j7 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8313_0_0v (by simp) n8313_0_0t7
private theorem n8313_0_0j8 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8313_0_0v (by simp) n8313_0_0t8
private theorem n8313_0_0j9 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8313_0_0v (by simp) n8313_0_0t9
private theorem n8313_0_0j4 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8313_valid endpointValue8314_valid endpointPass8313_4
private theorem n8313_0_0j10 : SpanFeatureComponent (atomOwner ⟨8313,by decide⟩) 133 (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8313_valid endpointValue8314_valid endpointPass8313_10
theorem atomReplay8313 : Numerics.SpanFeatureBounds (atomOwner ⟨8313,by decide⟩) (atomSpan ⟨8313,by decide⟩) (atomLeft ⟨8313,by decide⟩) (atomRight ⟨8313,by decide⟩) := by
  have hs : atomSpan ⟨8313,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8313,by decide⟩ = (⟨3782990753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8313,by decide⟩ = (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8313_0_0j0
  · exact n8313_0_0j1
  · exact n8313_0_0j2
  · exact n8313_0_0j3
  · exact n8313_0_0j4
  · exact n8313_0_0j5
  · exact n8313_0_0j6
  · exact n8313_0_0j7
  · exact n8313_0_0j8
  · exact n8313_0_0j9
  · exact n8313_0_0j10
private theorem n8314_0_0j0 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8314_0_0v (by simp) n8314_0_0t0
private theorem n8314_0_0j1 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8314_0_0v (by simp) n8314_0_0t1
private theorem n8314_0_0j2 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8314_0_0v (by simp) n8314_0_0t2
private theorem n8314_0_0j3 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8314_0_0v (by simp) n8314_0_0t3
private theorem n8314_0_0j5 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8314_0_0v (by simp) n8314_0_0t5
private theorem n8314_0_0j6 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8314_0_0v (fun _ => activeSpan133) n8314_0_0t6
private theorem n8314_0_0j7 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8314_0_0v (by simp) n8314_0_0t7
private theorem n8314_0_0j8 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8314_0_0v (by simp) n8314_0_0t8
private theorem n8314_0_0j9 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8314_0_0v (by simp) n8314_0_0t9
private theorem n8314_0_0j4 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8314_valid endpointValue8315_valid endpointPass8314_4
private theorem n8314_0_0j10 : SpanFeatureComponent (atomOwner ⟨8314,by decide⟩) 133 (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) (⟨115451,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8314_valid endpointValue8315_valid endpointPass8314_10
theorem atomReplay8314 : Numerics.SpanFeatureBounds (atomOwner ⟨8314,by decide⟩) (atomSpan ⟨8314,by decide⟩) (atomLeft ⟨8314,by decide⟩) (atomRight ⟨8314,by decide⟩) := by
  have hs : atomSpan ⟨8314,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8314,by decide⟩ = (⟨1120902099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8314,by decide⟩ = (⟨115451,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8314_0_0j0
  · exact n8314_0_0j1
  · exact n8314_0_0j2
  · exact n8314_0_0j3
  · exact n8314_0_0j4
  · exact n8314_0_0j5
  · exact n8314_0_0j6
  · exact n8314_0_0j7
  · exact n8314_0_0j8
  · exact n8314_0_0j9
  · exact n8314_0_0j10
private theorem n8315_0_0j0 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8315_0_0v (by simp) n8315_0_0t0
private theorem n8315_0_0j1 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8315_0_0v (by simp) n8315_0_0t1
private theorem n8315_0_0j2 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8315_0_0v (by simp) n8315_0_0t2
private theorem n8315_0_0j3 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8315_0_0v (by simp) n8315_0_0t3
private theorem n8315_0_0j5 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8315_0_0v (by simp) n8315_0_0t5
private theorem n8315_0_0j6 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8315_0_0v (fun _ => activeSpan133) n8315_0_0t6
private theorem n8315_0_0j7 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8315_0_0v (by simp) n8315_0_0t7
private theorem n8315_0_0j8 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8315_0_0v (by simp) n8315_0_0t8
private theorem n8315_0_0j9 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8315_0_0v (by simp) n8315_0_0t9
private theorem n8315_0_0j4 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8315_valid endpointValue8316_valid endpointPass8315_4
private theorem n8315_0_0j10 : SpanFeatureComponent (atomOwner ⟨8315,by decide⟩) 133 (⟨115451,172800,by decide,by decide⟩ : ℚ) (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8315_valid endpointValue8316_valid endpointPass8315_10
theorem atomReplay8315 : Numerics.SpanFeatureBounds (atomOwner ⟨8315,by decide⟩) (atomSpan ⟨8315,by decide⟩) (atomLeft ⟨8315,by decide⟩) (atomRight ⟨8315,by decide⟩) := by
  have hs : atomSpan ⟨8315,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8315,by decide⟩ = (⟨115451,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8315,by decide⟩ = (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8315_0_0j0
  · exact n8315_0_0j1
  · exact n8315_0_0j2
  · exact n8315_0_0j3
  · exact n8315_0_0j4
  · exact n8315_0_0j5
  · exact n8315_0_0j6
  · exact n8315_0_0j7
  · exact n8315_0_0j8
  · exact n8315_0_0j9
  · exact n8315_0_0j10
private theorem n8316_0_0j0 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8316_0_0v (by simp) n8316_0_0t0
private theorem n8316_0_0j1 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8316_0_0v (by simp) n8316_0_0t1
private theorem n8316_0_0j2 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8316_0_0v (by simp) n8316_0_0t2
private theorem n8316_0_0j3 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8316_0_0v (by simp) n8316_0_0t3
private theorem n8316_0_0j5 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8316_0_0v (by simp) n8316_0_0t5
private theorem n8316_0_0j6 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8316_0_0v (fun _ => activeSpan133) n8316_0_0t6
private theorem n8316_0_0j7 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8316_0_0v (by simp) n8316_0_0t7
private theorem n8316_0_0j8 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8316_0_0v (by simp) n8316_0_0t8
private theorem n8316_0_0j9 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8316_0_0v (by simp) n8316_0_0t9
private theorem n8316_0_0j4 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8316_valid endpointValue8317_valid endpointPass8316_4
private theorem n8316_0_0j10 : SpanFeatureComponent (atomOwner ⟨8316,by decide⟩) 133 (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) (⟨140118733,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8316_valid endpointValue8317_valid endpointPass8316_10
theorem atomReplay8316 : Numerics.SpanFeatureBounds (atomOwner ⟨8316,by decide⟩) (atomSpan ⟨8316,by decide⟩) (atomLeft ⟨8316,by decide⟩) (atomRight ⟨8316,by decide⟩) := by
  have hs : atomSpan ⟨8316,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8316,by decide⟩ = (⟨30265216831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8316,by decide⟩ = (⟨140118733,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8316_0_0j0
  · exact n8316_0_0j1
  · exact n8316_0_0j2
  · exact n8316_0_0j3
  · exact n8316_0_0j4
  · exact n8316_0_0j5
  · exact n8316_0_0j6
  · exact n8316_0_0j7
  · exact n8316_0_0j8
  · exact n8316_0_0j9
  · exact n8316_0_0j10
private theorem n8317_0_0j0 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8317_0_0v (by simp) n8317_0_0t0
private theorem n8317_0_0j1 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8317_0_0v (by simp) n8317_0_0t1
private theorem n8317_0_0j2 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8317_0_0v (by simp) n8317_0_0t2
private theorem n8317_0_0j3 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8317_0_0v (by simp) n8317_0_0t3
private theorem n8317_0_0j5 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8317_0_0v (by simp) n8317_0_0t5
private theorem n8317_0_0j6 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8317_0_0v (fun _ => activeSpan133) n8317_0_0t6
private theorem n8317_0_0j7 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8317_0_0v (by simp) n8317_0_0t7
private theorem n8317_0_0j8 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8317_0_0v (by simp) n8317_0_0t8
private theorem n8317_0_0j9 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8317_0_0v (by simp) n8317_0_0t9
private theorem n8317_0_0j4 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8317_valid endpointValue8318_valid endpointPass8317_4
private theorem n8317_0_0j10 : SpanFeatureComponent (atomOwner ⟨8317,by decide⟩) 133 (⟨140118733,209715200,by decide,by decide⟩ : ℚ) (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8317_valid endpointValue8318_valid endpointPass8317_10
theorem atomReplay8317 : Numerics.SpanFeatureBounds (atomOwner ⟨8317,by decide⟩) (atomSpan ⟨8317,by decide⟩) (atomLeft ⟨8317,by decide⟩) (atomRight ⟨8317,by decide⟩) := by
  have hs : atomSpan ⟨8317,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8317,by decide⟩ = (⟨140118733,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8317,by decide⟩ = (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8317_0_0j0
  · exact n8317_0_0j1
  · exact n8317_0_0j2
  · exact n8317_0_0j3
  · exact n8317_0_0j4
  · exact n8317_0_0j5
  · exact n8317_0_0j6
  · exact n8317_0_0j7
  · exact n8317_0_0j8
  · exact n8317_0_0j9
  · exact n8317_0_0j10
private theorem n8318_0_0j0 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8318_0_0v (by simp) n8318_0_0t0
private theorem n8318_0_0j1 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8318_0_0v (by simp) n8318_0_0t1
private theorem n8318_0_0j2 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8318_0_0v (by simp) n8318_0_0t2
private theorem n8318_0_0j3 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8318_0_0v (by simp) n8318_0_0t3
private theorem n8318_0_0j5 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8318_0_0v (by simp) n8318_0_0t5
private theorem n8318_0_0j6 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8318_0_0v (fun _ => activeSpan133) n8318_0_0t6
private theorem n8318_0_0j7 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8318_0_0v (by simp) n8318_0_0t7
private theorem n8318_0_0j8 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8318_0_0v (by simp) n8318_0_0t8
private theorem n8318_0_0j9 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8318_0_0v (by simp) n8318_0_0t9
private theorem n8318_0_0j4 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8318_valid endpointValue8319_valid endpointPass8318_4
private theorem n8318_0_0j10 : SpanFeatureComponent (atomOwner ⟨8318,by decide⟩) 133 (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) (⟨472914127,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8318_valid endpointValue8319_valid endpointPass8318_10
theorem atomReplay8318 : Numerics.SpanFeatureBounds (atomOwner ⟨8318,by decide⟩) (atomSpan ⟨8318,by decide⟩) (atomLeft ⟨8318,by decide⟩) (atomRight ⟨8318,by decide⟩) := by
  have hs : atomSpan ⟨8318,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8318,by decide⟩ = (⟨30266075429,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8318,by decide⟩ = (⟨472914127,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8318_0_0j0
  · exact n8318_0_0j1
  · exact n8318_0_0j2
  · exact n8318_0_0j3
  · exact n8318_0_0j4
  · exact n8318_0_0j5
  · exact n8318_0_0j6
  · exact n8318_0_0j7
  · exact n8318_0_0j8
  · exact n8318_0_0j9
  · exact n8318_0_0j10
private theorem n8319_0_0j0 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8319_0_0v (by simp) n8319_0_0t0
private theorem n8319_0_0j1 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8319_0_0v (by simp) n8319_0_0t1
private theorem n8319_0_0j2 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8319_0_0v (by simp) n8319_0_0t2
private theorem n8319_0_0j3 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8319_0_0v (by simp) n8319_0_0t3
private theorem n8319_0_0j5 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8319_0_0v (by simp) n8319_0_0t5
private theorem n8319_0_0j6 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8319_0_0v (fun _ => activeSpan133) n8319_0_0t6
private theorem n8319_0_0j7 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8319_0_0v (by simp) n8319_0_0t7
private theorem n8319_0_0j8 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8319_0_0v (by simp) n8319_0_0t8
private theorem n8319_0_0j9 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8319_0_0v (by simp) n8319_0_0t9
private theorem n8319_0_0j4 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8319_valid endpointValue8320_valid endpointPass8319_4
private theorem n8319_0_0j10 : SpanFeatureComponent (atomOwner ⟨8319,by decide⟩) 133 (⟨472914127,707788800,by decide,by decide⟩ : ℚ) (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8319_valid endpointValue8320_valid endpointPass8319_10
theorem atomReplay8319 : Numerics.SpanFeatureBounds (atomOwner ⟨8319,by decide⟩) (atomSpan ⟨8319,by decide⟩) (atomLeft ⟨8319,by decide⟩) (atomRight ⟨8319,by decide⟩) := by
  have hs : atomSpan ⟨8319,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8319,by decide⟩ = (⟨472914127,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8319,by decide⟩ = (⟨1120997497,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8319_0_0j0
  · exact n8319_0_0j1
  · exact n8319_0_0j2
  · exact n8319_0_0j3
  · exact n8319_0_0j4
  · exact n8319_0_0j5
  · exact n8319_0_0j6
  · exact n8319_0_0j7
  · exact n8319_0_0j8
  · exact n8319_0_0j9
  · exact n8319_0_0j10

theorem replayPart259 : CoversIndices AtomReplayed 8288 8320 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8288 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8288
  · intro h
    exact atomReplay8289
  · intro h
    exact atomReplay8290
  · intro h
    exact atomReplay8291
  · intro h
    exact atomReplay8292
  · intro h
    exact atomReplay8293
  · intro h
    exact atomReplay8294
  · intro h
    exact atomReplay8295
  · intro h
    exact atomReplay8296
  · intro h
    exact atomReplay8297
  · intro h
    exact atomReplay8298
  · intro h
    exact atomReplay8299
  · intro h
    exact atomReplay8300
  · intro h
    exact atomReplay8301
  · intro h
    exact atomReplay8302
  · intro h
    exact atomReplay8303
  · intro h
    exact atomReplay8304
  · intro h
    exact atomReplay8305
  · intro h
    exact atomReplay8306
  · intro h
    exact atomReplay8307
  · intro h
    exact atomReplay8308
  · intro h
    exact atomReplay8309
  · intro h
    exact atomReplay8310
  · intro h
    exact atomReplay8311
  · intro h
    exact atomReplay8312
  · intro h
    exact atomReplay8313
  · intro h
    exact atomReplay8314
  · intro h
    exact atomReplay8315
  · intro h
    exact atomReplay8316
  · intro h
    exact atomReplay8317
  · intro h
    exact atomReplay8318
  · intro h
    exact atomReplay8319
end Frankl.CertificateFeature
