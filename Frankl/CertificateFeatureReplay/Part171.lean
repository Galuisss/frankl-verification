import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part171
import Frankl.CertificateFeatureReplay.Part169
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5472_0_0j0 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5472_0_0v (by simp) n5472_0_0t0
private theorem n5472_0_0j1 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5472_0_0v (by simp) n5472_0_0t1
private theorem n5472_0_0j2 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5472_0_0v (by simp) n5472_0_0t2
private theorem n5472_0_0j3 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5472_0_0v (by simp) n5472_0_0t3
private theorem n5472_0_0j5 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5472_0_0v (by simp) n5472_0_0t5
private theorem n5472_0_0j6 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5472_0_0v (fun _ => activeSpan128) n5472_0_0t6
private theorem n5472_0_0j7 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5472_0_0v (by simp) n5472_0_0t7
private theorem n5472_0_0j8 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5472_0_0v (by simp) n5472_0_0t8
private theorem n5472_0_0j9 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5472_0_0v (by simp) n5472_0_0t9
private theorem n5472_0_0j4 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5472_valid endpointValue5473_valid endpointPass5472_4
private theorem n5472_0_0j10 : SpanFeatureComponent (atomOwner ⟨5472,by decide⟩) 128 (⟨33013,51200,by decide,by decide⟩ : ℚ) (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5472_valid endpointValue5473_valid endpointPass5472_10
theorem atomReplay5472 : Numerics.SpanFeatureBounds (atomOwner ⟨5472,by decide⟩) (atomSpan ⟨5472,by decide⟩) (atomLeft ⟨5472,by decide⟩) (atomRight ⟨5472,by decide⟩) := by
  have hs : atomSpan ⟨5472,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5472,by decide⟩ = (⟨33013,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5472,by decide⟩ = (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5472_0_0j0
  · exact n5472_0_0j1
  · exact n5472_0_0j2
  · exact n5472_0_0j3
  · exact n5472_0_0j4
  · exact n5472_0_0j5
  · exact n5472_0_0j6
  · exact n5472_0_0j7
  · exact n5472_0_0j8
  · exact n5472_0_0j9
  · exact n5472_0_0j10
private theorem n5473_0_0j0 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5473_0_0v (by simp) n5473_0_0t0
private theorem n5473_0_0j1 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5473_0_0v (by simp) n5473_0_0t1
private theorem n5473_0_0j2 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5473_0_0v (by simp) n5473_0_0t2
private theorem n5473_0_0j3 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5473_0_0v (by simp) n5473_0_0t3
private theorem n5473_0_0j5 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5473_0_0v (by simp) n5473_0_0t5
private theorem n5473_0_0j6 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5473_0_0v (fun _ => activeSpan128) n5473_0_0t6
private theorem n5473_0_0j7 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5473_0_0v (by simp) n5473_0_0t7
private theorem n5473_0_0j8 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5473_0_0v (by simp) n5473_0_0t8
private theorem n5473_0_0j9 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5473_0_0v (by simp) n5473_0_0t9
private theorem n5473_0_0j4 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5473_valid endpointValue5474_valid endpointPass5473_4
private theorem n5473_0_0j10 : SpanFeatureComponent (atomOwner ⟨5473,by decide⟩) 128 (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) (⟨456383591,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5473_valid endpointValue5474_valid endpointPass5473_10
theorem atomReplay5473 : Numerics.SpanFeatureBounds (atomOwner ⟨5473,by decide⟩) (atomSpan ⟨5473,by decide⟩) (atomLeft ⟨5473,by decide⟩) (atomRight ⟨5473,by decide⟩) := by
  have hs : atomSpan ⟨5473,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5473,by decide⟩ = (⟨3651021647,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5473,by decide⟩ = (⟨456383591,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5473_0_0j0
  · exact n5473_0_0j1
  · exact n5473_0_0j2
  · exact n5473_0_0j3
  · exact n5473_0_0j4
  · exact n5473_0_0j5
  · exact n5473_0_0j6
  · exact n5473_0_0j7
  · exact n5473_0_0j8
  · exact n5473_0_0j9
  · exact n5473_0_0j10
private theorem n5474_0_0j0 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5474_0_0v (by simp) n5474_0_0t0
private theorem n5474_0_0j1 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5474_0_0v (by simp) n5474_0_0t1
private theorem n5474_0_0j2 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5474_0_0v (by simp) n5474_0_0t2
private theorem n5474_0_0j3 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5474_0_0v (by simp) n5474_0_0t3
private theorem n5474_0_0j5 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5474_0_0v (by simp) n5474_0_0t5
private theorem n5474_0_0j6 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5474_0_0v (fun _ => activeSpan128) n5474_0_0t6
private theorem n5474_0_0j7 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5474_0_0v (by simp) n5474_0_0t7
private theorem n5474_0_0j8 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5474_0_0v (by simp) n5474_0_0t8
private theorem n5474_0_0j9 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5474_0_0v (by simp) n5474_0_0t9
private theorem n5474_0_0j4 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5474_valid endpointValue5475_valid endpointPass5474_4
private theorem n5474_0_0j10 : SpanFeatureComponent (atomOwner ⟨5474,by decide⟩) 128 (⟨456383591,707788800,by decide,by decide⟩ : ℚ) (⟨135226479,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5474_valid endpointValue5475_valid endpointPass5474_10
theorem atomReplay5474 : Numerics.SpanFeatureBounds (atomOwner ⟨5474,by decide⟩) (atomSpan ⟨5474,by decide⟩) (atomLeft ⟨5474,by decide⟩) (atomRight ⟨5474,by decide⟩) := by
  have hs : atomSpan ⟨5474,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5474,by decide⟩ = (⟨456383591,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5474,by decide⟩ = (⟨135226479,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5474_0_0j0
  · exact n5474_0_0j1
  · exact n5474_0_0j2
  · exact n5474_0_0j3
  · exact n5474_0_0j4
  · exact n5474_0_0j5
  · exact n5474_0_0j6
  · exact n5474_0_0j7
  · exact n5474_0_0j8
  · exact n5474_0_0j9
  · exact n5474_0_0j10
private theorem n5475_0_0j0 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5475_0_0v (by simp) n5475_0_0t0
private theorem n5475_0_0j1 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5475_0_0v (by simp) n5475_0_0t1
private theorem n5475_0_0j2 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5475_0_0v (by simp) n5475_0_0t2
private theorem n5475_0_0j3 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5475_0_0v (by simp) n5475_0_0t3
private theorem n5475_0_0j5 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5475_0_0v (by simp) n5475_0_0t5
private theorem n5475_0_0j6 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5475_0_0v (fun _ => activeSpan128) n5475_0_0t6
private theorem n5475_0_0j7 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5475_0_0v (by simp) n5475_0_0t7
private theorem n5475_0_0j8 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5475_0_0v (by simp) n5475_0_0t8
private theorem n5475_0_0j9 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5475_0_0v (by simp) n5475_0_0t9
private theorem n5475_0_0j4 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5475_valid endpointValue5476_valid endpointPass5475_4
private theorem n5475_0_0j10 : SpanFeatureComponent (atomOwner ⟨5475,by decide⟩) 128 (⟨135226479,209715200,by decide,by decide⟩ : ℚ) (⟨57049379,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5475_valid endpointValue5476_valid endpointPass5475_10
theorem atomReplay5475 : Numerics.SpanFeatureBounds (atomOwner ⟨5475,by decide⟩) (atomSpan ⟨5475,by decide⟩) (atomLeft ⟨5475,by decide⟩) (atomRight ⟨5475,by decide⟩) := by
  have hs : atomSpan ⟨5475,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5475,by decide⟩ = (⟨135226479,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5475,by decide⟩ = (⟨57049379,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5475_0_0j0
  · exact n5475_0_0j1
  · exact n5475_0_0j2
  · exact n5475_0_0j3
  · exact n5475_0_0j4
  · exact n5475_0_0j5
  · exact n5475_0_0j6
  · exact n5475_0_0j7
  · exact n5475_0_0j8
  · exact n5475_0_0j9
  · exact n5475_0_0j10
private theorem n5476_0_0j0 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5476_0_0v (by simp) n5476_0_0t0
private theorem n5476_0_0j1 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5476_0_0v (by simp) n5476_0_0t1
private theorem n5476_0_0j2 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5476_0_0v (by simp) n5476_0_0t2
private theorem n5476_0_0j3 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5476_0_0v (by simp) n5476_0_0t3
private theorem n5476_0_0j5 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5476_0_0v (by simp) n5476_0_0t5
private theorem n5476_0_0j6 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5476_0_0v (fun _ => activeSpan128) n5476_0_0t6
private theorem n5476_0_0j7 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5476_0_0v (by simp) n5476_0_0t7
private theorem n5476_0_0j8 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5476_0_0v (by simp) n5476_0_0t8
private theorem n5476_0_0j9 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5476_0_0v (by simp) n5476_0_0t9
private theorem n5476_0_0j4 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5476_valid endpointValue5477_valid endpointPass5476_4
private theorem n5476_0_0j10 : SpanFeatureComponent (atomOwner ⟨5476,by decide⟩) 128 (⟨57049379,88473600,by decide,by decide⟩ : ℚ) (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5476_valid endpointValue5477_valid endpointPass5476_10
theorem atomReplay5476 : Numerics.SpanFeatureBounds (atomOwner ⟨5476,by decide⟩) (atomSpan ⟨5476,by decide⟩) (atomLeft ⟨5476,by decide⟩) (atomRight ⟨5476,by decide⟩) := by
  have hs : atomSpan ⟨5476,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5476,by decide⟩ = (⟨57049379,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5476,by decide⟩ = (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5476_0_0j0
  · exact n5476_0_0j1
  · exact n5476_0_0j2
  · exact n5476_0_0j3
  · exact n5476_0_0j4
  · exact n5476_0_0j5
  · exact n5476_0_0j6
  · exact n5476_0_0j7
  · exact n5476_0_0j8
  · exact n5476_0_0j9
  · exact n5476_0_0j10
private theorem n5477_0_0j0 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5477_0_0v (by simp) n5477_0_0t0
private theorem n5477_0_0j1 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5477_0_0v (by simp) n5477_0_0t1
private theorem n5477_0_0j2 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5477_0_0v (by simp) n5477_0_0t2
private theorem n5477_0_0j3 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5477_0_0v (by simp) n5477_0_0t3
private theorem n5477_0_0j5 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5477_0_0v (by simp) n5477_0_0t5
private theorem n5477_0_0j6 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5477_0_0v (fun _ => activeSpan128) n5477_0_0t6
private theorem n5477_0_0j7 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5477_0_0v (by simp) n5477_0_0t7
private theorem n5477_0_0j8 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5477_0_0v (by simp) n5477_0_0t8
private theorem n5477_0_0j9 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5477_0_0v (by simp) n5477_0_0t9
private theorem n5477_0_0j4 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5477_valid endpointValue5478_valid endpointPass5477_4
private theorem n5477_0_0j10 : SpanFeatureComponent (atomOwner ⟨5477,by decide⟩) 128 (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) (⟨16903927,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5477_valid endpointValue5478_valid endpointPass5477_10
theorem atomReplay5477 : Numerics.SpanFeatureBounds (atomOwner ⟨5477,by decide⟩) (atomSpan ⟨5477,by decide⟩) (atomLeft ⟨5477,by decide⟩) (atomRight ⟨5477,by decide⟩) := by
  have hs : atomSpan ⟨5477,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5477,by decide⟩ = (⟨3651204691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5477,by decide⟩ = (⟨16903927,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5477_0_0j0
  · exact n5477_0_0j1
  · exact n5477_0_0j2
  · exact n5477_0_0j3
  · exact n5477_0_0j4
  · exact n5477_0_0j5
  · exact n5477_0_0j6
  · exact n5477_0_0j7
  · exact n5477_0_0j8
  · exact n5477_0_0j9
  · exact n5477_0_0j10
private theorem n5478_0_0j0 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5478_0_0v (by simp) n5478_0_0t0
private theorem n5478_0_0j1 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5478_0_0v (by simp) n5478_0_0t1
private theorem n5478_0_0j2 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5478_0_0v (by simp) n5478_0_0t2
private theorem n5478_0_0j3 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5478_0_0v (by simp) n5478_0_0t3
private theorem n5478_0_0j5 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5478_0_0v (by simp) n5478_0_0t5
private theorem n5478_0_0j6 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5478_0_0v (fun _ => activeSpan128) n5478_0_0t6
private theorem n5478_0_0j7 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5478_0_0v (by simp) n5478_0_0t7
private theorem n5478_0_0j8 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5478_0_0v (by simp) n5478_0_0t8
private theorem n5478_0_0j9 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5478_0_0v (by simp) n5478_0_0t9
private theorem n5478_0_0j4 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5478_valid endpointValue5479_valid endpointPass5478_4
private theorem n5478_0_0j10 : SpanFeatureComponent (atomOwner ⟨5478,by decide⟩) 128 (⟨16903927,26214400,by decide,by decide⟩ : ℚ) (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5478_valid endpointValue5479_valid endpointPass5478_10
theorem atomReplay5478 : Numerics.SpanFeatureBounds (atomOwner ⟨5478,by decide⟩) (atomSpan ⟨5478,by decide⟩) (atomLeft ⟨5478,by decide⟩) (atomRight ⟨5478,by decide⟩) := by
  have hs : atomSpan ⟨5478,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5478,by decide⟩ = (⟨16903927,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5478,by decide⟩ = (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5478_0_0j0
  · exact n5478_0_0j1
  · exact n5478_0_0j2
  · exact n5478_0_0j3
  · exact n5478_0_0j4
  · exact n5478_0_0j5
  · exact n5478_0_0j6
  · exact n5478_0_0j7
  · exact n5478_0_0j8
  · exact n5478_0_0j9
  · exact n5478_0_0j10
private theorem n5479_0_0j0 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5479_0_0v (by simp) n5479_0_0t0
private theorem n5479_0_0j1 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5479_0_0v (by simp) n5479_0_0t1
private theorem n5479_0_0j2 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5479_0_0v (by simp) n5479_0_0t2
private theorem n5479_0_0j3 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5479_0_0v (by simp) n5479_0_0t3
private theorem n5479_0_0j5 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5479_0_0v (by simp) n5479_0_0t5
private theorem n5479_0_0j6 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5479_0_0v (fun _ => activeSpan128) n5479_0_0t6
private theorem n5479_0_0j7 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5479_0_0v (by simp) n5479_0_0t7
private theorem n5479_0_0j8 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5479_0_0v (by simp) n5479_0_0t8
private theorem n5479_0_0j9 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5479_0_0v (by simp) n5479_0_0t9
private theorem n5479_0_0j4 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5479_valid endpointValue5480_valid endpointPass5479_4
private theorem n5479_0_0j10 : SpanFeatureComponent (atomOwner ⟨5479,by decide⟩) 128 (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) (⟨7131509,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5479_valid endpointValue5480_valid endpointPass5479_10
theorem atomReplay5479 : Numerics.SpanFeatureBounds (atomOwner ⟨5479,by decide⟩) (atomSpan ⟨5479,by decide⟩) (atomLeft ⟨5479,by decide⟩) (atomRight ⟨5479,by decide⟩) := by
  have hs : atomSpan ⟨5479,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5479,by decide⟩ = (⟨3651290873,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5479,by decide⟩ = (⟨7131509,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5479_0_0j0
  · exact n5479_0_0j1
  · exact n5479_0_0j2
  · exact n5479_0_0j3
  · exact n5479_0_0j4
  · exact n5479_0_0j5
  · exact n5479_0_0j6
  · exact n5479_0_0j7
  · exact n5479_0_0j8
  · exact n5479_0_0j9
  · exact n5479_0_0j10
private theorem n5480_0_0j0 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5480_0_0v (by simp) n5480_0_0t0
private theorem n5480_0_0j1 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5480_0_0v (by simp) n5480_0_0t1
private theorem n5480_0_0j2 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5480_0_0v (by simp) n5480_0_0t2
private theorem n5480_0_0j3 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5480_0_0v (by simp) n5480_0_0t3
private theorem n5480_0_0j5 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5480_0_0v (by simp) n5480_0_0t5
private theorem n5480_0_0j6 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5480_0_0v (fun _ => activeSpan128) n5480_0_0t6
private theorem n5480_0_0j7 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5480_0_0v (by simp) n5480_0_0t7
private theorem n5480_0_0j8 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5480_0_0v (by simp) n5480_0_0t8
private theorem n5480_0_0j9 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5480_0_0v (by simp) n5480_0_0t9
private theorem n5480_0_0j4 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5480_valid endpointValue5481_valid endpointPass5480_4
private theorem n5480_0_0j10 : SpanFeatureComponent (atomOwner ⟨5480,by decide⟩) 128 (⟨7131509,11059200,by decide,by decide⟩ : ℚ) (⟨135236053,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5480_valid endpointValue5481_valid endpointPass5480_10
theorem atomReplay5480 : Numerics.SpanFeatureBounds (atomOwner ⟨5480,by decide⟩) (atomSpan ⟨5480,by decide⟩) (atomLeft ⟨5480,by decide⟩) (atomRight ⟨5480,by decide⟩) := by
  have hs : atomSpan ⟨5480,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5480,by decide⟩ = (⟨7131509,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5480,by decide⟩ = (⟨135236053,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5480_0_0j0
  · exact n5480_0_0j1
  · exact n5480_0_0j2
  · exact n5480_0_0j3
  · exact n5480_0_0j4
  · exact n5480_0_0j5
  · exact n5480_0_0j6
  · exact n5480_0_0j7
  · exact n5480_0_0j8
  · exact n5480_0_0j9
  · exact n5480_0_0j10
private theorem n5481_0_0j0 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5481_0_0v (by simp) n5481_0_0t0
private theorem n5481_0_0j1 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5481_0_0v (by simp) n5481_0_0t1
private theorem n5481_0_0j2 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5481_0_0v (by simp) n5481_0_0t2
private theorem n5481_0_0j3 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5481_0_0v (by simp) n5481_0_0t3
private theorem n5481_0_0j5 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5481_0_0v (by simp) n5481_0_0t5
private theorem n5481_0_0j6 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5481_0_0v (fun _ => activeSpan128) n5481_0_0t6
private theorem n5481_0_0j7 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5481_0_0v (by simp) n5481_0_0t7
private theorem n5481_0_0j8 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5481_0_0v (by simp) n5481_0_0t8
private theorem n5481_0_0j9 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5481_0_0v (by simp) n5481_0_0t9
private theorem n5481_0_0j4 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5481_valid endpointValue5482_valid endpointPass5481_4
private theorem n5481_0_0j10 : SpanFeatureComponent (atomOwner ⟨5481,by decide⟩) 128 (⟨135236053,209715200,by decide,by decide⟩ : ℚ) (⟨456426667,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5481_valid endpointValue5482_valid endpointPass5481_10
theorem atomReplay5481 : Numerics.SpanFeatureBounds (atomOwner ⟨5481,by decide⟩) (atomSpan ⟨5481,by decide⟩) (atomLeft ⟨5481,by decide⟩) (atomRight ⟨5481,by decide⟩) := by
  have hs : atomSpan ⟨5481,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5481,by decide⟩ = (⟨135236053,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5481,by decide⟩ = (⟨456426667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5481_0_0j0
  · exact n5481_0_0j1
  · exact n5481_0_0j2
  · exact n5481_0_0j3
  · exact n5481_0_0j4
  · exact n5481_0_0j5
  · exact n5481_0_0j6
  · exact n5481_0_0j7
  · exact n5481_0_0j8
  · exact n5481_0_0j9
  · exact n5481_0_0j10
private theorem n5482_0_0j0 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5482_0_0v (by simp) n5482_0_0t0
private theorem n5482_0_0j1 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5482_0_0v (by simp) n5482_0_0t1
private theorem n5482_0_0j2 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5482_0_0v (by simp) n5482_0_0t2
private theorem n5482_0_0j3 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5482_0_0v (by simp) n5482_0_0t3
private theorem n5482_0_0j5 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5482_0_0v (by simp) n5482_0_0t5
private theorem n5482_0_0j6 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5482_0_0v (fun _ => activeSpan128) n5482_0_0t6
private theorem n5482_0_0j7 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5482_0_0v (by simp) n5482_0_0t7
private theorem n5482_0_0j8 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5482_0_0v (by simp) n5482_0_0t8
private theorem n5482_0_0j9 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5482_0_0v (by simp) n5482_0_0t9
private theorem n5482_0_0j4 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5482_valid endpointValue5483_valid endpointPass5482_4
private theorem n5482_0_0j10 : SpanFeatureComponent (atomOwner ⟨5482,by decide⟩) 128 (⟨456426667,707788800,by decide,by decide⟩ : ℚ) (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5482_valid endpointValue5483_valid endpointPass5482_10
theorem atomReplay5482 : Numerics.SpanFeatureBounds (atomOwner ⟨5482,by decide⟩) (atomSpan ⟨5482,by decide⟩) (atomLeft ⟨5482,by decide⟩) (atomRight ⟨5482,by decide⟩) := by
  have hs : atomSpan ⟨5482,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5482,by decide⟩ = (⟨456426667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5482,by decide⟩ = (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5482_0_0j0
  · exact n5482_0_0j1
  · exact n5482_0_0j2
  · exact n5482_0_0j3
  · exact n5482_0_0j4
  · exact n5482_0_0j5
  · exact n5482_0_0j6
  · exact n5482_0_0j7
  · exact n5482_0_0j8
  · exact n5482_0_0j9
  · exact n5482_0_0j10
private theorem n5483_0_0j0 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5483_0_0v (by simp) n5483_0_0t0
private theorem n5483_0_0j1 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5483_0_0v (by simp) n5483_0_0t1
private theorem n5483_0_0j2 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5483_0_0v (by simp) n5483_0_0t2
private theorem n5483_0_0j3 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5483_0_0v (by simp) n5483_0_0t3
private theorem n5483_0_0j5 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5483_0_0v (by simp) n5483_0_0t5
private theorem n5483_0_0j6 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5483_0_0v (fun _ => activeSpan128) n5483_0_0t6
private theorem n5483_0_0j7 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5483_0_0v (by simp) n5483_0_0t7
private theorem n5483_0_0j8 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5483_0_0v (by simp) n5483_0_0t8
private theorem n5483_0_0j9 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5483_0_0v (by simp) n5483_0_0t9
private theorem n5483_0_0j4 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5483_valid endpointValue5484_valid endpointPass5483_4
private theorem n5483_0_0j10 : SpanFeatureComponent (atomOwner ⟨5483,by decide⟩) 128 (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) (⟨2113131,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5483_valid endpointValue5484_valid endpointPass5483_10
theorem atomReplay5483 : Numerics.SpanFeatureBounds (atomOwner ⟨5483,by decide⟩) (atomSpan ⟨5483,by decide⟩) (atomLeft ⟨5483,by decide⟩) (atomRight ⟨5483,by decide⟩) := by
  have hs : atomSpan ⟨5483,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5483,by decide⟩ = (⟨3651452317,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5483,by decide⟩ = (⟨2113131,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5483_0_0j0
  · exact n5483_0_0j1
  · exact n5483_0_0j2
  · exact n5483_0_0j3
  · exact n5483_0_0j4
  · exact n5483_0_0j5
  · exact n5483_0_0j6
  · exact n5483_0_0j7
  · exact n5483_0_0j8
  · exact n5483_0_0j9
  · exact n5483_0_0j10
private theorem n5484_0_0j0 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5484_0_0v (by simp) n5484_0_0t0
private theorem n5484_0_0j1 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5484_0_0v (by simp) n5484_0_0t1
private theorem n5484_0_0j2 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5484_0_0v (by simp) n5484_0_0t2
private theorem n5484_0_0j3 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5484_0_0v (by simp) n5484_0_0t3
private theorem n5484_0_0j5 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5484_0_0v (by simp) n5484_0_0t5
private theorem n5484_0_0j6 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5484_0_0v (fun _ => activeSpan128) n5484_0_0t6
private theorem n5484_0_0j7 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5484_0_0v (by simp) n5484_0_0t7
private theorem n5484_0_0j8 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5484_0_0v (by simp) n5484_0_0t8
private theorem n5484_0_0j9 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5484_0_0v (by simp) n5484_0_0t9
private theorem n5484_0_0j4 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5484_valid endpointValue5485_valid endpointPass5484_4
private theorem n5484_0_0j10 : SpanFeatureComponent (atomOwner ⟨5484,by decide⟩) 128 (⟨2113131,3276800,by decide,by decide⟩ : ℚ) (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5484_valid endpointValue5485_valid endpointPass5484_10
theorem atomReplay5484 : Numerics.SpanFeatureBounds (atomOwner ⟨5484,by decide⟩) (atomSpan ⟨5484,by decide⟩) (atomLeft ⟨5484,by decide⟩) (atomRight ⟨5484,by decide⟩) := by
  have hs : atomSpan ⟨5484,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5484,by decide⟩ = (⟨2113131,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5484,by decide⟩ = (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5484_0_0j0
  · exact n5484_0_0j1
  · exact n5484_0_0j2
  · exact n5484_0_0j3
  · exact n5484_0_0j4
  · exact n5484_0_0j5
  · exact n5484_0_0j6
  · exact n5484_0_0j7
  · exact n5484_0_0j8
  · exact n5484_0_0j9
  · exact n5484_0_0j10
private theorem n5485_0_0j0 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5485_0_0v (by simp) n5485_0_0t0
private theorem n5485_0_0j1 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5485_0_0v (by simp) n5485_0_0t1
private theorem n5485_0_0j2 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5485_0_0v (by simp) n5485_0_0t2
private theorem n5485_0_0j3 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5485_0_0v (by simp) n5485_0_0t3
private theorem n5485_0_0j5 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5485_0_0v (by simp) n5485_0_0t5
private theorem n5485_0_0j6 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5485_0_0v (fun _ => activeSpan128) n5485_0_0t6
private theorem n5485_0_0j7 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5485_0_0v (by simp) n5485_0_0t7
private theorem n5485_0_0j8 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5485_0_0v (by simp) n5485_0_0t8
private theorem n5485_0_0j9 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5485_0_0v (by simp) n5485_0_0t9
private theorem n5485_0_0j4 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5485_valid endpointValue5486_valid endpointPass5485_4
private theorem n5485_0_0j10 : SpanFeatureComponent (atomOwner ⟨5485,by decide⟩) 128 (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) (⟨456445457,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5485_valid endpointValue5486_valid endpointPass5485_10
theorem atomReplay5485 : Numerics.SpanFeatureBounds (atomOwner ⟨5485,by decide⟩) (atomSpan ⟨5485,by decide⟩) (atomLeft ⟨5485,by decide⟩) (atomRight ⟨5485,by decide⟩) := by
  have hs : atomSpan ⟨5485,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5485,by decide⟩ = (⟨3651527483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5485,by decide⟩ = (⟨456445457,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5485_0_0j0
  · exact n5485_0_0j1
  · exact n5485_0_0j2
  · exact n5485_0_0j3
  · exact n5485_0_0j4
  · exact n5485_0_0j5
  · exact n5485_0_0j6
  · exact n5485_0_0j7
  · exact n5485_0_0j8
  · exact n5485_0_0j9
  · exact n5485_0_0j10
private theorem n5486_0_0j0 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5486_0_0v (by simp) n5486_0_0t0
private theorem n5486_0_0j1 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5486_0_0v (by simp) n5486_0_0t1
private theorem n5486_0_0j2 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5486_0_0v (by simp) n5486_0_0t2
private theorem n5486_0_0j3 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5486_0_0v (by simp) n5486_0_0t3
private theorem n5486_0_0j5 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5486_0_0v (by simp) n5486_0_0t5
private theorem n5486_0_0j6 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5486_0_0v (fun _ => activeSpan128) n5486_0_0t6
private theorem n5486_0_0j7 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5486_0_0v (by simp) n5486_0_0t7
private theorem n5486_0_0j8 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5486_0_0v (by simp) n5486_0_0t8
private theorem n5486_0_0j9 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5486_0_0v (by simp) n5486_0_0t9
private theorem n5486_0_0j4 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5486_valid endpointValue5487_valid endpointPass5486_4
private theorem n5486_0_0j10 : SpanFeatureComponent (atomOwner ⟨5486,by decide⟩) 128 (⟨456445457,707788800,by decide,by decide⟩ : ℚ) (⟨135244403,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5486_valid endpointValue5487_valid endpointPass5486_10
theorem atomReplay5486 : Numerics.SpanFeatureBounds (atomOwner ⟨5486,by decide⟩) (atomSpan ⟨5486,by decide⟩) (atomLeft ⟨5486,by decide⟩) (atomRight ⟨5486,by decide⟩) := by
  have hs : atomSpan ⟨5486,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5486,by decide⟩ = (⟨456445457,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5486,by decide⟩ = (⟨135244403,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5486_0_0j0
  · exact n5486_0_0j1
  · exact n5486_0_0j2
  · exact n5486_0_0j3
  · exact n5486_0_0j4
  · exact n5486_0_0j5
  · exact n5486_0_0j6
  · exact n5486_0_0j7
  · exact n5486_0_0j8
  · exact n5486_0_0j9
  · exact n5486_0_0j10
private theorem n5487_0_0j0 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5487_0_0v (by simp) n5487_0_0t0
private theorem n5487_0_0j1 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5487_0_0v (by simp) n5487_0_0t1
private theorem n5487_0_0j2 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5487_0_0v (by simp) n5487_0_0t2
private theorem n5487_0_0j3 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5487_0_0v (by simp) n5487_0_0t3
private theorem n5487_0_0j5 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5487_0_0v (by simp) n5487_0_0t5
private theorem n5487_0_0j6 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5487_0_0v (fun _ => activeSpan128) n5487_0_0t6
private theorem n5487_0_0j7 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5487_0_0v (by simp) n5487_0_0t7
private theorem n5487_0_0j8 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5487_0_0v (by simp) n5487_0_0t8
private theorem n5487_0_0j9 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5487_0_0v (by simp) n5487_0_0t9
private theorem n5487_0_0j4 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5487_valid endpointValue5488_valid endpointPass5487_4
private theorem n5487_0_0j10 : SpanFeatureComponent (atomOwner ⟨5487,by decide⟩) 128 (⟨135244403,209715200,by decide,by decide⟩ : ℚ) (⟨111439,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5487_valid endpointValue5488_valid endpointPass5487_10
theorem atomReplay5487 : Numerics.SpanFeatureBounds (atomOwner ⟨5487,by decide⟩) (atomSpan ⟨5487,by decide⟩) (atomLeft ⟨5487,by decide⟩) (atomRight ⟨5487,by decide⟩) := by
  have hs : atomSpan ⟨5487,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5487,by decide⟩ = (⟨135244403,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5487,by decide⟩ = (⟨111439,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5487_0_0j0
  · exact n5487_0_0j1
  · exact n5487_0_0j2
  · exact n5487_0_0j3
  · exact n5487_0_0j4
  · exact n5487_0_0j5
  · exact n5487_0_0j6
  · exact n5487_0_0j7
  · exact n5487_0_0j8
  · exact n5487_0_0j9
  · exact n5487_0_0j10
private theorem n5488_0_0j0 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5488_0_0v (by simp) n5488_0_0t0
private theorem n5488_0_0j1 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5488_0_0v (by simp) n5488_0_0t1
private theorem n5488_0_0j2 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5488_0_0v (by simp) n5488_0_0t2
private theorem n5488_0_0j3 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5488_0_0v (by simp) n5488_0_0t3
private theorem n5488_0_0j5 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5488_0_0v (by simp) n5488_0_0t5
private theorem n5488_0_0j6 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5488_0_0v (fun _ => activeSpan128) n5488_0_0t6
private theorem n5488_0_0j7 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5488_0_0v (by simp) n5488_0_0t7
private theorem n5488_0_0j8 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5488_0_0v (by simp) n5488_0_0t8
private theorem n5488_0_0j9 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5488_0_0v (by simp) n5488_0_0t9
private theorem n5488_0_0j4 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5488_valid endpointValue5489_valid endpointPass5488_4
private theorem n5488_0_0j10 : SpanFeatureComponent (atomOwner ⟨5488,by decide⟩) 128 (⟨111439,172800,by decide,by decide⟩ : ℚ) (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5488_valid endpointValue5489_valid endpointPass5488_10
theorem atomReplay5488 : Numerics.SpanFeatureBounds (atomOwner ⟨5488,by decide⟩) (atomSpan ⟨5488,by decide⟩) (atomLeft ⟨5488,by decide⟩) (atomRight ⟨5488,by decide⟩) := by
  have hs : atomSpan ⟨5488,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5488,by decide⟩ = (⟨111439,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5488,by decide⟩ = (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5488_0_0j0
  · exact n5488_0_0j1
  · exact n5488_0_0j2
  · exact n5488_0_0j3
  · exact n5488_0_0j4
  · exact n5488_0_0j5
  · exact n5488_0_0j6
  · exact n5488_0_0j7
  · exact n5488_0_0j8
  · exact n5488_0_0j9
  · exact n5488_0_0j10
private theorem n5489_0_0j0 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5489_0_0v (by simp) n5489_0_0t0
private theorem n5489_0_0j1 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5489_0_0v (by simp) n5489_0_0t1
private theorem n5489_0_0j2 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5489_0_0v (by simp) n5489_0_0t2
private theorem n5489_0_0j3 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5489_0_0v (by simp) n5489_0_0t3
private theorem n5489_0_0j5 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5489_0_0v (by simp) n5489_0_0t5
private theorem n5489_0_0j6 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5489_0_0v (fun _ => activeSpan128) n5489_0_0t6
private theorem n5489_0_0j7 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5489_0_0v (by simp) n5489_0_0t7
private theorem n5489_0_0j8 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5489_0_0v (by simp) n5489_0_0t8
private theorem n5489_0_0j9 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5489_0_0v (by simp) n5489_0_0t9
private theorem n5489_0_0j4 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5489_valid endpointValue5490_valid endpointPass5489_4
private theorem n5489_0_0j10 : SpanFeatureComponent (atomOwner ⟨5489,by decide⟩) 128 (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) (⟨16906013,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5489_valid endpointValue5490_valid endpointPass5489_10
theorem atomReplay5489 : Numerics.SpanFeatureBounds (atomOwner ⟨5489,by decide⟩) (atomSpan ⟨5489,by decide⟩) (atomLeft ⟨5489,by decide⟩) (atomRight ⟨5489,by decide⟩) := by
  have hs : atomSpan ⟨5489,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5489,by decide⟩ = (⟨3651666463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5489,by decide⟩ = (⟨16906013,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5489_0_0j0
  · exact n5489_0_0j1
  · exact n5489_0_0j2
  · exact n5489_0_0j3
  · exact n5489_0_0j4
  · exact n5489_0_0j5
  · exact n5489_0_0j6
  · exact n5489_0_0j7
  · exact n5489_0_0j8
  · exact n5489_0_0j9
  · exact n5489_0_0j10
private theorem n5490_0_0j0 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5490_0_0v (by simp) n5490_0_0t0
private theorem n5490_0_0j1 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5490_0_0v (by simp) n5490_0_0t1
private theorem n5490_0_0j2 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5490_0_0v (by simp) n5490_0_0t2
private theorem n5490_0_0j3 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5490_0_0v (by simp) n5490_0_0t3
private theorem n5490_0_0j5 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5490_0_0v (by simp) n5490_0_0t5
private theorem n5490_0_0j6 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5490_0_0v (fun _ => activeSpan128) n5490_0_0t6
private theorem n5490_0_0j7 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5490_0_0v (by simp) n5490_0_0t7
private theorem n5490_0_0j8 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5490_0_0v (by simp) n5490_0_0t8
private theorem n5490_0_0j9 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5490_0_0v (by simp) n5490_0_0t9
private theorem n5490_0_0j4 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5490_valid endpointValue5491_valid endpointPass5490_4
private theorem n5490_0_0j10 : SpanFeatureComponent (atomOwner ⟨5490,by decide⟩) 128 (⟨16906013,26214400,by decide,by decide⟩ : ℚ) (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5490_valid endpointValue5491_valid endpointPass5490_10
theorem atomReplay5490 : Numerics.SpanFeatureBounds (atomOwner ⟨5490,by decide⟩) (atomSpan ⟨5490,by decide⟩) (atomLeft ⟨5490,by decide⟩) (atomRight ⟨5490,by decide⟩) := by
  have hs : atomSpan ⟨5490,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5490,by decide⟩ = (⟨16906013,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5490,by decide⟩ = (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5490_0_0j0
  · exact n5490_0_0j1
  · exact n5490_0_0j2
  · exact n5490_0_0j3
  · exact n5490_0_0j4
  · exact n5490_0_0j5
  · exact n5490_0_0j6
  · exact n5490_0_0j7
  · exact n5490_0_0j8
  · exact n5490_0_0j9
  · exact n5490_0_0j10
private theorem n5491_0_0j0 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5491_0_0v (by simp) n5491_0_0t0
private theorem n5491_0_0j1 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5491_0_0v (by simp) n5491_0_0t1
private theorem n5491_0_0j2 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5491_0_0v (by simp) n5491_0_0t2
private theorem n5491_0_0j3 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5491_0_0v (by simp) n5491_0_0t3
private theorem n5491_0_0j5 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5491_0_0v (by simp) n5491_0_0t5
private theorem n5491_0_0j6 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5491_0_0v (fun _ => activeSpan128) n5491_0_0t6
private theorem n5491_0_0j7 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5491_0_0v (by simp) n5491_0_0t7
private theorem n5491_0_0j8 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5491_0_0v (by simp) n5491_0_0t8
private theorem n5491_0_0j9 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5491_0_0v (by simp) n5491_0_0t9
private theorem n5491_0_0j4 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5491_valid endpointValue5492_valid endpointPass5491_4
private theorem n5491_0_0j10 : SpanFeatureComponent (atomOwner ⟨5491,by decide⟩) 128 (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) (⟨57058759,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5491_valid endpointValue5492_valid endpointPass5491_10
theorem atomReplay5491 : Numerics.SpanFeatureBounds (atomOwner ⟨5491,by decide⟩) (atomSpan ⟨5491,by decide⟩) (atomLeft ⟨5491,by decide⟩) (atomRight ⟨5491,by decide⟩) := by
  have hs : atomSpan ⟨5491,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5491,by decide⟩ = (⟨3651730181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5491,by decide⟩ = (⟨57058759,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5491_0_0j0
  · exact n5491_0_0j1
  · exact n5491_0_0j2
  · exact n5491_0_0j3
  · exact n5491_0_0j4
  · exact n5491_0_0j5
  · exact n5491_0_0j6
  · exact n5491_0_0j7
  · exact n5491_0_0j8
  · exact n5491_0_0j9
  · exact n5491_0_0j10
private theorem n5492_0_0j0 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5492_0_0v (by simp) n5492_0_0t0
private theorem n5492_0_0j1 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5492_0_0v (by simp) n5492_0_0t1
private theorem n5492_0_0j2 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5492_0_0v (by simp) n5492_0_0t2
private theorem n5492_0_0j3 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5492_0_0v (by simp) n5492_0_0t3
private theorem n5492_0_0j5 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5492_0_0v (by simp) n5492_0_0t5
private theorem n5492_0_0j6 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5492_0_0v (fun _ => activeSpan128) n5492_0_0t6
private theorem n5492_0_0j7 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5492_0_0v (by simp) n5492_0_0t7
private theorem n5492_0_0j8 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5492_0_0v (by simp) n5492_0_0t8
private theorem n5492_0_0j9 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5492_0_0v (by simp) n5492_0_0t9
private theorem n5492_0_0j4 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5492_valid endpointValue5493_valid endpointPass5492_4
private theorem n5492_0_0j10 : SpanFeatureComponent (atomOwner ⟨5492,by decide⟩) 128 (⟨57058759,88473600,by decide,by decide⟩ : ℚ) (⟨135251481,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5492_valid endpointValue5493_valid endpointPass5492_10
theorem atomReplay5492 : Numerics.SpanFeatureBounds (atomOwner ⟨5492,by decide⟩) (atomSpan ⟨5492,by decide⟩) (atomLeft ⟨5492,by decide⟩) (atomRight ⟨5492,by decide⟩) := by
  have hs : atomSpan ⟨5492,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5492,by decide⟩ = (⟨57058759,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5492,by decide⟩ = (⟨135251481,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5492_0_0j0
  · exact n5492_0_0j1
  · exact n5492_0_0j2
  · exact n5492_0_0j3
  · exact n5492_0_0j4
  · exact n5492_0_0j5
  · exact n5492_0_0j6
  · exact n5492_0_0j7
  · exact n5492_0_0j8
  · exact n5492_0_0j9
  · exact n5492_0_0j10
private theorem n5493_0_0j0 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5493_0_0v (by simp) n5493_0_0t0
private theorem n5493_0_0j1 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5493_0_0v (by simp) n5493_0_0t1
private theorem n5493_0_0j2 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5493_0_0v (by simp) n5493_0_0t2
private theorem n5493_0_0j3 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5493_0_0v (by simp) n5493_0_0t3
private theorem n5493_0_0j5 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5493_0_0v (by simp) n5493_0_0t5
private theorem n5493_0_0j6 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5493_0_0v (fun _ => activeSpan128) n5493_0_0t6
private theorem n5493_0_0j7 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5493_0_0v (by simp) n5493_0_0t7
private theorem n5493_0_0j8 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5493_0_0v (by simp) n5493_0_0t8
private theorem n5493_0_0j9 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5493_0_0v (by simp) n5493_0_0t9
private theorem n5493_0_0j4 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5493_valid endpointValue5494_valid endpointPass5493_4
private theorem n5493_0_0j10 : SpanFeatureComponent (atomOwner ⟨5493,by decide⟩) 128 (⟨135251481,209715200,by decide,by decide⟩ : ℚ) (⟨456477301,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5493_valid endpointValue5494_valid endpointPass5493_10
theorem atomReplay5493 : Numerics.SpanFeatureBounds (atomOwner ⟨5493,by decide⟩) (atomSpan ⟨5493,by decide⟩) (atomLeft ⟨5493,by decide⟩) (atomRight ⟨5493,by decide⟩) := by
  have hs : atomSpan ⟨5493,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5493,by decide⟩ = (⟨135251481,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5493,by decide⟩ = (⟨456477301,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5493_0_0j0
  · exact n5493_0_0j1
  · exact n5493_0_0j2
  · exact n5493_0_0j3
  · exact n5493_0_0j4
  · exact n5493_0_0j5
  · exact n5493_0_0j6
  · exact n5493_0_0j7
  · exact n5493_0_0j8
  · exact n5493_0_0j9
  · exact n5493_0_0j10
private theorem n5494_0_0j0 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5494_0_0v (by simp) n5494_0_0t0
private theorem n5494_0_0j1 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5494_0_0v (by simp) n5494_0_0t1
private theorem n5494_0_0j2 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5494_0_0v (by simp) n5494_0_0t2
private theorem n5494_0_0j3 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5494_0_0v (by simp) n5494_0_0t3
private theorem n5494_0_0j5 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5494_0_0v (by simp) n5494_0_0t5
private theorem n5494_0_0j6 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5494_0_0v (fun _ => activeSpan128) n5494_0_0t6
private theorem n5494_0_0j7 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5494_0_0v (by simp) n5494_0_0t7
private theorem n5494_0_0j8 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5494_0_0v (by simp) n5494_0_0t8
private theorem n5494_0_0j9 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5494_0_0v (by simp) n5494_0_0t9
private theorem n5494_0_0j4 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5494_valid endpointValue5495_valid endpointPass5494_4
private theorem n5494_0_0j10 : SpanFeatureComponent (atomOwner ⟨5494,by decide⟩) 128 (⟨456477301,707788800,by decide,by decide⟩ : ℚ) (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5494_valid endpointValue5495_valid endpointPass5494_10
theorem atomReplay5494 : Numerics.SpanFeatureBounds (atomOwner ⟨5494,by decide⟩) (atomSpan ⟨5494,by decide⟩) (atomLeft ⟨5494,by decide⟩) (atomRight ⟨5494,by decide⟩) := by
  have hs : atomSpan ⟨5494,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5494,by decide⟩ = (⟨456477301,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5494,by decide⟩ = (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5494_0_0j0
  · exact n5494_0_0j1
  · exact n5494_0_0j2
  · exact n5494_0_0j3
  · exact n5494_0_0j4
  · exact n5494_0_0j5
  · exact n5494_0_0j6
  · exact n5494_0_0j7
  · exact n5494_0_0j8
  · exact n5494_0_0j9
  · exact n5494_0_0j10
private theorem n5495_0_0j0 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5495_0_0v (by simp) n5495_0_0t0
private theorem n5495_0_0j1 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5495_0_0v (by simp) n5495_0_0t1
private theorem n5495_0_0j2 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5495_0_0v (by simp) n5495_0_0t2
private theorem n5495_0_0j3 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5495_0_0v (by simp) n5495_0_0t3
private theorem n5495_0_0j5 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5495_0_0v (by simp) n5495_0_0t5
private theorem n5495_0_0j6 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5495_0_0v (fun _ => activeSpan128) n5495_0_0t6
private theorem n5495_0_0j7 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5495_0_0v (by simp) n5495_0_0t7
private theorem n5495_0_0j8 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5495_0_0v (by simp) n5495_0_0t8
private theorem n5495_0_0j9 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5495_0_0v (by simp) n5495_0_0t9
private theorem n5495_0_0j4 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5495_valid endpointValue5496_valid endpointPass5495_4
private theorem n5495_0_0j10 : SpanFeatureComponent (atomOwner ⟨5495,by decide⟩) 128 (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) (⟨264169,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5495_valid endpointValue5496_valid endpointPass5495_10
theorem atomReplay5495 : Numerics.SpanFeatureBounds (atomOwner ⟨5495,by decide⟩) (atomSpan ⟨5495,by decide⟩) (atomLeft ⟨5495,by decide⟩) (atomRight ⟨5495,by decide⟩) := by
  have hs : atomSpan ⟨5495,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5495,by decide⟩ = (⟨3651845833,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5495,by decide⟩ = (⟨264169,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5495_0_0j0
  · exact n5495_0_0j1
  · exact n5495_0_0j2
  · exact n5495_0_0j3
  · exact n5495_0_0j4
  · exact n5495_0_0j5
  · exact n5495_0_0j6
  · exact n5495_0_0j7
  · exact n5495_0_0j8
  · exact n5495_0_0j9
  · exact n5495_0_0j10
private theorem n5496_0_0j0 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5496_0_0v (by simp) n5496_0_0t0
private theorem n5496_0_0j1 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5496_0_0v (by simp) n5496_0_0t1
private theorem n5496_0_0j2 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5496_0_0v (by simp) n5496_0_0t2
private theorem n5496_0_0j3 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5496_0_0v (by simp) n5496_0_0t3
private theorem n5496_0_0j5 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5496_0_0v (by simp) n5496_0_0t5
private theorem n5496_0_0j6 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5496_0_0v (fun _ => activeSpan128) n5496_0_0t6
private theorem n5496_0_0j7 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5496_0_0v (by simp) n5496_0_0t7
private theorem n5496_0_0j8 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5496_0_0v (by simp) n5496_0_0t8
private theorem n5496_0_0j9 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5496_0_0v (by simp) n5496_0_0t9
private theorem n5496_0_0j4 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5496_valid endpointValue5497_valid endpointPass5496_4
private theorem n5496_0_0j10 : SpanFeatureComponent (atomOwner ⟨5496,by decide⟩) 128 (⟨264169,409600,by decide,by decide⟩ : ℚ) (⟨456490259,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5496_valid endpointValue5497_valid endpointPass5496_10
theorem atomReplay5496 : Numerics.SpanFeatureBounds (atomOwner ⟨5496,by decide⟩) (atomSpan ⟨5496,by decide⟩) (atomLeft ⟨5496,by decide⟩) (atomRight ⟨5496,by decide⟩) := by
  have hs : atomSpan ⟨5496,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5496,by decide⟩ = (⟨264169,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5496,by decide⟩ = (⟨456490259,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5496_0_0j0
  · exact n5496_0_0j1
  · exact n5496_0_0j2
  · exact n5496_0_0j3
  · exact n5496_0_0j4
  · exact n5496_0_0j5
  · exact n5496_0_0j6
  · exact n5496_0_0j7
  · exact n5496_0_0j8
  · exact n5496_0_0j9
  · exact n5496_0_0j10
private theorem n5497_0_0j0 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5497_0_0v (by simp) n5497_0_0t0
private theorem n5497_0_0j1 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5497_0_0v (by simp) n5497_0_0t1
private theorem n5497_0_0j2 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5497_0_0v (by simp) n5497_0_0t2
private theorem n5497_0_0j3 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5497_0_0v (by simp) n5497_0_0t3
private theorem n5497_0_0j5 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5497_0_0v (by simp) n5497_0_0t5
private theorem n5497_0_0j6 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5497_0_0v (fun _ => activeSpan128) n5497_0_0t6
private theorem n5497_0_0j7 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5497_0_0v (by simp) n5497_0_0t7
private theorem n5497_0_0j8 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5497_0_0v (by simp) n5497_0_0t8
private theorem n5497_0_0j9 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5497_0_0v (by simp) n5497_0_0t9
private theorem n5497_0_0j4 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5497_valid endpointValue5498_valid endpointPass5497_4
private theorem n5497_0_0j10 : SpanFeatureComponent (atomOwner ⟨5497,by decide⟩) 128 (⟨456490259,707788800,by decide,by decide⟩ : ℚ) (⟨57061997,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5497_valid endpointValue5498_valid endpointPass5497_10
theorem atomReplay5497 : Numerics.SpanFeatureBounds (atomOwner ⟨5497,by decide⟩) (atomSpan ⟨5497,by decide⟩) (atomLeft ⟨5497,by decide⟩) (atomRight ⟨5497,by decide⟩) := by
  have hs : atomSpan ⟨5497,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5497,by decide⟩ = (⟨456490259,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5497,by decide⟩ = (⟨57061997,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5497_0_0j0
  · exact n5497_0_0j1
  · exact n5497_0_0j2
  · exact n5497_0_0j3
  · exact n5497_0_0j4
  · exact n5497_0_0j5
  · exact n5497_0_0j6
  · exact n5497_0_0j7
  · exact n5497_0_0j8
  · exact n5497_0_0j9
  · exact n5497_0_0j10
private theorem n5498_0_0j0 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5498_0_0v (by simp) n5498_0_0t0
private theorem n5498_0_0j1 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5498_0_0v (by simp) n5498_0_0t1
private theorem n5498_0_0j2 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5498_0_0v (by simp) n5498_0_0t2
private theorem n5498_0_0j3 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5498_0_0v (by simp) n5498_0_0t3
private theorem n5498_0_0j5 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5498_0_0v (by simp) n5498_0_0t5
private theorem n5498_0_0j6 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5498_0_0v (fun _ => activeSpan128) n5498_0_0t6
private theorem n5498_0_0j7 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5498_0_0v (by simp) n5498_0_0t7
private theorem n5498_0_0j8 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5498_0_0v (by simp) n5498_0_0t8
private theorem n5498_0_0j9 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5498_0_0v (by simp) n5498_0_0t9
private theorem n5498_0_0j4 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5498_valid endpointValue5499_valid endpointPass5498_4
private theorem n5498_0_0j10 : SpanFeatureComponent (atomOwner ⟨5498,by decide⟩) 128 (⟨57061997,88473600,by decide,by decide⟩ : ℚ) (⟨16907451,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5498_valid endpointValue5499_valid endpointPass5498_10
theorem atomReplay5498 : Numerics.SpanFeatureBounds (atomOwner ⟨5498,by decide⟩) (atomSpan ⟨5498,by decide⟩) (atomLeft ⟨5498,by decide⟩) (atomRight ⟨5498,by decide⟩) := by
  have hs : atomSpan ⟨5498,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5498,by decide⟩ = (⟨57061997,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5498,by decide⟩ = (⟨16907451,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5498_0_0j0
  · exact n5498_0_0j1
  · exact n5498_0_0j2
  · exact n5498_0_0j3
  · exact n5498_0_0j4
  · exact n5498_0_0j5
  · exact n5498_0_0j6
  · exact n5498_0_0j7
  · exact n5498_0_0j8
  · exact n5498_0_0j9
  · exact n5498_0_0j10
private theorem n5499_0_0j0 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5499_0_0v (by simp) n5499_0_0t0
private theorem n5499_0_0j1 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5499_0_0v (by simp) n5499_0_0t1
private theorem n5499_0_0j2 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5499_0_0v (by simp) n5499_0_0t2
private theorem n5499_0_0j3 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5499_0_0v (by simp) n5499_0_0t3
private theorem n5499_0_0j5 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5499_0_0v (by simp) n5499_0_0t5
private theorem n5499_0_0j6 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5499_0_0v (fun _ => activeSpan128) n5499_0_0t6
private theorem n5499_0_0j7 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5499_0_0v (by simp) n5499_0_0t7
private theorem n5499_0_0j8 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5499_0_0v (by simp) n5499_0_0t8
private theorem n5499_0_0j9 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5499_0_0v (by simp) n5499_0_0t9
private theorem n5499_0_0j4 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5499_valid endpointValue5500_valid endpointPass5499_4
private theorem n5499_0_0j10 : SpanFeatureComponent (atomOwner ⟨5499,by decide⟩) 128 (⟨16907451,26214400,by decide,by decide⟩ : ℚ) (⟨891613,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5499_valid endpointValue5500_valid endpointPass5499_10
theorem atomReplay5499 : Numerics.SpanFeatureBounds (atomOwner ⟨5499,by decide⟩) (atomSpan ⟨5499,by decide⟩) (atomLeft ⟨5499,by decide⟩) (atomRight ⟨5499,by decide⟩) := by
  have hs : atomSpan ⟨5499,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5499,by decide⟩ = (⟨16907451,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5499,by decide⟩ = (⟨891613,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5499_0_0j0
  · exact n5499_0_0j1
  · exact n5499_0_0j2
  · exact n5499_0_0j3
  · exact n5499_0_0j4
  · exact n5499_0_0j5
  · exact n5499_0_0j6
  · exact n5499_0_0j7
  · exact n5499_0_0j8
  · exact n5499_0_0j9
  · exact n5499_0_0j10
private theorem n5500_0_0j0 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5500_0_0v (by simp) n5500_0_0t0
private theorem n5500_0_0j1 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5500_0_0v (by simp) n5500_0_0t1
private theorem n5500_0_0j2 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5500_0_0v (by simp) n5500_0_0t2
private theorem n5500_0_0j3 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5500_0_0v (by simp) n5500_0_0t3
private theorem n5500_0_0j5 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5500_0_0v (by simp) n5500_0_0t5
private theorem n5500_0_0j6 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5500_0_0v (fun _ => activeSpan128) n5500_0_0t6
private theorem n5500_0_0j7 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5500_0_0v (by simp) n5500_0_0t7
private theorem n5500_0_0j8 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5500_0_0v (by simp) n5500_0_0t8
private theorem n5500_0_0j9 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5500_0_0v (by simp) n5500_0_0t9
private theorem n5500_0_0j4 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5500_valid endpointValue5501_valid endpointPass5500_4
private theorem n5500_0_0j10 : SpanFeatureComponent (atomOwner ⟨5500,by decide⟩) 128 (⟨891613,1382400,by decide,by decide⟩ : ℚ) (⟨456510007,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5500_valid endpointValue5501_valid endpointPass5500_10
theorem atomReplay5500 : Numerics.SpanFeatureBounds (atomOwner ⟨5500,by decide⟩) (atomSpan ⟨5500,by decide⟩) (atomLeft ⟨5500,by decide⟩) (atomRight ⟨5500,by decide⟩) := by
  have hs : atomSpan ⟨5500,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5500,by decide⟩ = (⟨891613,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5500,by decide⟩ = (⟨456510007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5500_0_0j0
  · exact n5500_0_0j1
  · exact n5500_0_0j2
  · exact n5500_0_0j3
  · exact n5500_0_0j4
  · exact n5500_0_0j5
  · exact n5500_0_0j6
  · exact n5500_0_0j7
  · exact n5500_0_0j8
  · exact n5500_0_0j9
  · exact n5500_0_0j10
private theorem n5501_0_0j0 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5501_0_0v (by simp) n5501_0_0t0
private theorem n5501_0_0j1 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5501_0_0v (by simp) n5501_0_0t1
private theorem n5501_0_0j2 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5501_0_0v (by simp) n5501_0_0t2
private theorem n5501_0_0j3 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5501_0_0v (by simp) n5501_0_0t3
private theorem n5501_0_0j5 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5501_0_0v (by simp) n5501_0_0t5
private theorem n5501_0_0j6 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5501_0_0v (fun _ => activeSpan128) n5501_0_0t6
private theorem n5501_0_0j7 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5501_0_0v (by simp) n5501_0_0t7
private theorem n5501_0_0j8 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5501_0_0v (by simp) n5501_0_0t8
private theorem n5501_0_0j9 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5501_0_0v (by simp) n5501_0_0t9
private theorem n5501_0_0j4 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5501_valid endpointValue5502_valid endpointPass5501_4
private theorem n5501_0_0j10 : SpanFeatureComponent (atomOwner ⟨5501,by decide⟩) 128 (⟨456510007,707788800,by decide,by decide⟩ : ℚ) (⟨2113489,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5501_valid endpointValue5502_valid endpointPass5501_10
theorem atomReplay5501 : Numerics.SpanFeatureBounds (atomOwner ⟨5501,by decide⟩) (atomSpan ⟨5501,by decide⟩) (atomLeft ⟨5501,by decide⟩) (atomRight ⟨5501,by decide⟩) := by
  have hs : atomSpan ⟨5501,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5501,by decide⟩ = (⟨456510007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5501,by decide⟩ = (⟨2113489,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5501_0_0j0
  · exact n5501_0_0j1
  · exact n5501_0_0j2
  · exact n5501_0_0j3
  · exact n5501_0_0j4
  · exact n5501_0_0j5
  · exact n5501_0_0j6
  · exact n5501_0_0j7
  · exact n5501_0_0j8
  · exact n5501_0_0j9
  · exact n5501_0_0j10
private theorem n5502_0_0j0 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5502_0_0v (by simp) n5502_0_0t0
private theorem n5502_0_0j1 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5502_0_0v (by simp) n5502_0_0t1
private theorem n5502_0_0j2 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5502_0_0v (by simp) n5502_0_0t2
private theorem n5502_0_0j3 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5502_0_0v (by simp) n5502_0_0t3
private theorem n5502_0_0j5 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5502_0_0v (by simp) n5502_0_0t5
private theorem n5502_0_0j6 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5502_0_0v (fun _ => activeSpan128) n5502_0_0t6
private theorem n5502_0_0j7 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5502_0_0v (by simp) n5502_0_0t7
private theorem n5502_0_0j8 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5502_0_0v (by simp) n5502_0_0t8
private theorem n5502_0_0j9 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5502_0_0v (by simp) n5502_0_0t9
private theorem n5502_0_0j4 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5502_valid endpointValue5503_valid endpointPass5502_4
private theorem n5502_0_0j10 : SpanFeatureComponent (atomOwner ⟨5502,by decide⟩) 128 (⟨2113489,3276800,by decide,by decide⟩ : ℚ) (⟨7133113,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5502_valid endpointValue5503_valid endpointPass5502_10
theorem atomReplay5502 : Numerics.SpanFeatureBounds (atomOwner ⟨5502,by decide⟩) (atomSpan ⟨5502,by decide⟩) (atomLeft ⟨5502,by decide⟩) (atomRight ⟨5502,by decide⟩) := by
  have hs : atomSpan ⟨5502,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5502,by decide⟩ = (⟨2113489,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5502,by decide⟩ = (⟨7133113,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5502_0_0j0
  · exact n5502_0_0j1
  · exact n5502_0_0j2
  · exact n5502_0_0j3
  · exact n5502_0_0j4
  · exact n5502_0_0j5
  · exact n5502_0_0j6
  · exact n5502_0_0j7
  · exact n5502_0_0j8
  · exact n5502_0_0j9
  · exact n5502_0_0j10
private theorem n5503_0_0j0 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5503_0_0v (by simp) n5503_0_0t0
private theorem n5503_0_0j1 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5503_0_0v (by simp) n5503_0_0t1
private theorem n5503_0_0j2 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5503_0_0v (by simp) n5503_0_0t2
private theorem n5503_0_0j3 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5503_0_0v (by simp) n5503_0_0t3
private theorem n5503_0_0j5 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5503_0_0v (by simp) n5503_0_0t5
private theorem n5503_0_0j6 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5503_0_0v (fun _ => activeSpan128) n5503_0_0t6
private theorem n5503_0_0j7 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5503_0_0v (by simp) n5503_0_0t7
private theorem n5503_0_0j8 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5503_0_0v (by simp) n5503_0_0t8
private theorem n5503_0_0j9 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5503_0_0v (by simp) n5503_0_0t9
private theorem n5503_0_0j4 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5503_valid endpointValue5504_valid endpointPass5503_4
private theorem n5503_0_0j10 : SpanFeatureComponent (atomOwner ⟨5503,by decide⟩) 128 (⟨7133113,11059200,by decide,by decide⟩ : ℚ) (⟨129,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5503_valid endpointValue5504_valid endpointPass5503_10
theorem atomReplay5503 : Numerics.SpanFeatureBounds (atomOwner ⟨5503,by decide⟩) (atomSpan ⟨5503,by decide⟩) (atomLeft ⟨5503,by decide⟩) (atomRight ⟨5503,by decide⟩) := by
  have hs : atomSpan ⟨5503,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5503,by decide⟩ = (⟨7133113,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5503,by decide⟩ = (⟨129,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5503_0_0j0
  · exact n5503_0_0j1
  · exact n5503_0_0j2
  · exact n5503_0_0j3
  · exact n5503_0_0j4
  · exact n5503_0_0j5
  · exact n5503_0_0j6
  · exact n5503_0_0j7
  · exact n5503_0_0j8
  · exact n5503_0_0j9
  · exact n5503_0_0j10

theorem replayPart171 : CoversIndices AtomReplayed 5472 5504 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5472 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5472
  · intro h
    exact atomReplay5473
  · intro h
    exact atomReplay5474
  · intro h
    exact atomReplay5475
  · intro h
    exact atomReplay5476
  · intro h
    exact atomReplay5477
  · intro h
    exact atomReplay5478
  · intro h
    exact atomReplay5479
  · intro h
    exact atomReplay5480
  · intro h
    exact atomReplay5481
  · intro h
    exact atomReplay5482
  · intro h
    exact atomReplay5483
  · intro h
    exact atomReplay5484
  · intro h
    exact atomReplay5485
  · intro h
    exact atomReplay5486
  · intro h
    exact atomReplay5487
  · intro h
    exact atomReplay5488
  · intro h
    exact atomReplay5489
  · intro h
    exact atomReplay5490
  · intro h
    exact atomReplay5491
  · intro h
    exact atomReplay5492
  · intro h
    exact atomReplay5493
  · intro h
    exact atomReplay5494
  · intro h
    exact atomReplay5495
  · intro h
    exact atomReplay5496
  · intro h
    exact atomReplay5497
  · intro h
    exact atomReplay5498
  · intro h
    exact atomReplay5499
  · intro h
    exact atomReplay5500
  · intro h
    exact atomReplay5501
  · intro h
    exact atomReplay5502
  · intro h
    exact atomReplay5503
end Frankl.CertificateFeature
