import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part214
import Frankl.CertificateFeatureReplay.Part212
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6848_0_0j0 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6848_0_0v (by simp) n6848_0_0t0
private theorem n6848_0_0j1 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6848_0_0v (by simp) n6848_0_0t1
private theorem n6848_0_0j2 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6848_0_0v (by simp) n6848_0_0t2
private theorem n6848_0_0j3 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6848_0_0v (by simp) n6848_0_0t3
private theorem n6848_0_0j5 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6848_0_0v (by simp) n6848_0_0t5
private theorem n6848_0_0j6 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6848_0_0v (fun _ => activeSpan131) n6848_0_0t6
private theorem n6848_0_0j7 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6848_0_0v (by simp) n6848_0_0t7
private theorem n6848_0_0j8 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6848_0_0v (by simp) n6848_0_0t8
private theorem n6848_0_0j9 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6848_0_0v (by simp) n6848_0_0t9
private theorem n6848_0_0j4 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6848_valid endpointValue6849_valid endpointPass6848_4
private theorem n6848_0_0j10 : SpanFeatureComponent (atomOwner ⟨6848,by decide⟩) 131 (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) (⟨137467831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6848_valid endpointValue6849_valid endpointPass6848_10
theorem atomReplay6848 : Numerics.SpanFeatureBounds (atomOwner ⟨6848,by decide⟩) (atomSpan ⟨6848,by decide⟩) (atomLeft ⟨6848,by decide⟩) (atomRight ⟨6848,by decide⟩) := by
  have hs : atomSpan ⟨6848,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6848,by decide⟩ = (⟨29692774099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6848,by decide⟩ = (⟨137467831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6848_0_0j0
  · exact n6848_0_0j1
  · exact n6848_0_0j2
  · exact n6848_0_0j3
  · exact n6848_0_0j4
  · exact n6848_0_0j5
  · exact n6848_0_0j6
  · exact n6848_0_0j7
  · exact n6848_0_0j8
  · exact n6848_0_0j9
  · exact n6848_0_0j10
private theorem n6849_0_0j0 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6849_0_0v (by simp) n6849_0_0t0
private theorem n6849_0_0j1 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6849_0_0v (by simp) n6849_0_0t1
private theorem n6849_0_0j2 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6849_0_0v (by simp) n6849_0_0t2
private theorem n6849_0_0j3 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6849_0_0v (by simp) n6849_0_0t3
private theorem n6849_0_0j5 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6849_0_0v (by simp) n6849_0_0t5
private theorem n6849_0_0j6 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6849_0_0v (fun _ => activeSpan131) n6849_0_0t6
private theorem n6849_0_0j7 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6849_0_0v (by simp) n6849_0_0t7
private theorem n6849_0_0j8 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6849_0_0v (by simp) n6849_0_0t8
private theorem n6849_0_0j9 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6849_0_0v (by simp) n6849_0_0t9
private theorem n6849_0_0j4 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6849_valid endpointValue6850_valid endpointPass6849_4
private theorem n6849_0_0j10 : SpanFeatureComponent (atomOwner ⟨6849,by decide⟩) 131 (⟨137467831,209715200,by decide,by decide⟩ : ℚ) (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6849_valid endpointValue6850_valid endpointPass6849_10
theorem atomReplay6849 : Numerics.SpanFeatureBounds (atomOwner ⟨6849,by decide⟩) (atomSpan ⟨6849,by decide⟩) (atomLeft ⟨6849,by decide⟩) (atomRight ⟨6849,by decide⟩) := by
  have hs : atomSpan ⟨6849,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6849,by decide⟩ = (⟨137467831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6849,by decide⟩ = (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6849_0_0j0
  · exact n6849_0_0j1
  · exact n6849_0_0j2
  · exact n6849_0_0j3
  · exact n6849_0_0j4
  · exact n6849_0_0j5
  · exact n6849_0_0j6
  · exact n6849_0_0j7
  · exact n6849_0_0j8
  · exact n6849_0_0j9
  · exact n6849_0_0j10
private theorem n6850_0_0j0 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6850_0_0v (by simp) n6850_0_0t0
private theorem n6850_0_0j1 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6850_0_0v (by simp) n6850_0_0t1
private theorem n6850_0_0j2 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6850_0_0v (by simp) n6850_0_0t2
private theorem n6850_0_0j3 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6850_0_0v (by simp) n6850_0_0t3
private theorem n6850_0_0j5 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6850_0_0v (by simp) n6850_0_0t5
private theorem n6850_0_0j6 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6850_0_0v (fun _ => activeSpan131) n6850_0_0t6
private theorem n6850_0_0j7 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6850_0_0v (by simp) n6850_0_0t7
private theorem n6850_0_0j8 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6850_0_0v (by simp) n6850_0_0t8
private theorem n6850_0_0j9 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6850_0_0v (by simp) n6850_0_0t9
private theorem n6850_0_0j4 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6850_valid endpointValue6851_valid endpointPass6850_4
private theorem n6850_0_0j10 : SpanFeatureComponent (atomOwner ⟨6850,by decide⟩) 131 (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) (⟨57995333,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6850_valid endpointValue6851_valid endpointPass6850_10
theorem atomReplay6850 : Numerics.SpanFeatureBounds (atomOwner ⟨6850,by decide⟩) (atomSpan ⟨6850,by decide⟩) (atomLeft ⟨6850,by decide⟩) (atomRight ⟨6850,by decide⟩) := by
  have hs : atomSpan ⟨6850,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6850,by decide⟩ = (⟨29693330297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6850,by decide⟩ = (⟨57995333,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6850_0_0j0
  · exact n6850_0_0j1
  · exact n6850_0_0j2
  · exact n6850_0_0j3
  · exact n6850_0_0j4
  · exact n6850_0_0j5
  · exact n6850_0_0j6
  · exact n6850_0_0j7
  · exact n6850_0_0j8
  · exact n6850_0_0j9
  · exact n6850_0_0j10
private theorem n6851_0_0j0 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6851_0_0v (by simp) n6851_0_0t0
private theorem n6851_0_0j1 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6851_0_0v (by simp) n6851_0_0t1
private theorem n6851_0_0j2 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6851_0_0v (by simp) n6851_0_0t2
private theorem n6851_0_0j3 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6851_0_0v (by simp) n6851_0_0t3
private theorem n6851_0_0j5 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6851_0_0v (by simp) n6851_0_0t5
private theorem n6851_0_0j6 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6851_0_0v (fun _ => activeSpan131) n6851_0_0t6
private theorem n6851_0_0j7 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6851_0_0v (by simp) n6851_0_0t7
private theorem n6851_0_0j8 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6851_0_0v (by simp) n6851_0_0t8
private theorem n6851_0_0j9 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6851_0_0v (by simp) n6851_0_0t9
private theorem n6851_0_0j4 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6851_valid endpointValue6852_valid endpointPass6851_4
private theorem n6851_0_0j10 : SpanFeatureComponent (atomOwner ⟨6851,by decide⟩) 131 (⟨57995333,88473600,by decide,by decide⟩ : ℚ) (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6851_valid endpointValue6852_valid endpointPass6851_10
theorem atomReplay6851 : Numerics.SpanFeatureBounds (atomOwner ⟨6851,by decide⟩) (atomSpan ⟨6851,by decide⟩) (atomLeft ⟨6851,by decide⟩) (atomRight ⟨6851,by decide⟩) := by
  have hs : atomSpan ⟨6851,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6851,by decide⟩ = (⟨57995333,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6851,by decide⟩ = (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6851_0_0j0
  · exact n6851_0_0j1
  · exact n6851_0_0j2
  · exact n6851_0_0j3
  · exact n6851_0_0j4
  · exact n6851_0_0j5
  · exact n6851_0_0j6
  · exact n6851_0_0j7
  · exact n6851_0_0j8
  · exact n6851_0_0j9
  · exact n6851_0_0j10
private theorem n6852_0_0j0 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6852_0_0v (by simp) n6852_0_0t0
private theorem n6852_0_0j1 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6852_0_0v (by simp) n6852_0_0t1
private theorem n6852_0_0j2 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6852_0_0v (by simp) n6852_0_0t2
private theorem n6852_0_0j3 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6852_0_0v (by simp) n6852_0_0t3
private theorem n6852_0_0j5 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6852_0_0v (by simp) n6852_0_0t5
private theorem n6852_0_0j6 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6852_0_0v (fun _ => activeSpan131) n6852_0_0t6
private theorem n6852_0_0j7 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6852_0_0v (by simp) n6852_0_0t7
private theorem n6852_0_0j8 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6852_0_0v (by simp) n6852_0_0t8
private theorem n6852_0_0j9 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6852_0_0v (by simp) n6852_0_0t9
private theorem n6852_0_0j4 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6852_valid endpointValue6853_valid endpointPass6852_4
private theorem n6852_0_0j10 : SpanFeatureComponent (atomOwner ⟨6852,by decide⟩) 131 (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6852_valid endpointValue6853_valid endpointPass6852_10
theorem atomReplay6852 : Numerics.SpanFeatureBounds (atomOwner ⟨6852,by decide⟩) (atomSpan ⟨6852,by decide⟩) (atomLeft ⟨6852,by decide⟩) (atomRight ⟨6852,by decide⟩) := by
  have hs : atomSpan ⟨6852,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6852,by decide⟩ = (⟨1099773781,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6852,by decide⟩ = (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6852_0_0j0
  · exact n6852_0_0j1
  · exact n6852_0_0j2
  · exact n6852_0_0j3
  · exact n6852_0_0j4
  · exact n6852_0_0j5
  · exact n6852_0_0j6
  · exact n6852_0_0j7
  · exact n6852_0_0j8
  · exact n6852_0_0j9
  · exact n6852_0_0j10
private theorem n6853_0_0j0 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6853_0_0v (by simp) n6853_0_0t0
private theorem n6853_0_0j1 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6853_0_0v (by simp) n6853_0_0t1
private theorem n6853_0_0j2 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6853_0_0v (by simp) n6853_0_0t2
private theorem n6853_0_0j3 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6853_0_0v (by simp) n6853_0_0t3
private theorem n6853_0_0j5 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6853_0_0v (by simp) n6853_0_0t5
private theorem n6853_0_0j6 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6853_0_0v (fun _ => activeSpan131) n6853_0_0t6
private theorem n6853_0_0j7 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6853_0_0v (by simp) n6853_0_0t7
private theorem n6853_0_0j8 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6853_0_0v (by simp) n6853_0_0t8
private theorem n6853_0_0j9 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6853_0_0v (by simp) n6853_0_0t9
private theorem n6853_0_0j4 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6853_valid endpointValue6854_valid endpointPass6853_4
private theorem n6853_0_0j10 : SpanFeatureComponent (atomOwner ⟨6853,by decide⟩) 131 (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6853_valid endpointValue6854_valid endpointPass6853_10
theorem atomReplay6853 : Numerics.SpanFeatureBounds (atomOwner ⟨6853,by decide⟩) (atomSpan ⟨6853,by decide⟩) (atomLeft ⟨6853,by decide⟩) (atomRight ⟨6853,by decide⟩) := by
  have hs : atomSpan ⟨6853,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6853,by decide⟩ = (⟨3711771883,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6853,by decide⟩ = (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6853_0_0j0
  · exact n6853_0_0j1
  · exact n6853_0_0j2
  · exact n6853_0_0j3
  · exact n6853_0_0j4
  · exact n6853_0_0j5
  · exact n6853_0_0j6
  · exact n6853_0_0j7
  · exact n6853_0_0j8
  · exact n6853_0_0j9
  · exact n6853_0_0j10
private theorem n6854_0_0j0 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6854_0_0v (by simp) n6854_0_0t0
private theorem n6854_0_0j1 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6854_0_0v (by simp) n6854_0_0t1
private theorem n6854_0_0j2 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6854_0_0v (by simp) n6854_0_0t2
private theorem n6854_0_0j3 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6854_0_0v (by simp) n6854_0_0t3
private theorem n6854_0_0j5 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6854_0_0v (by simp) n6854_0_0t5
private theorem n6854_0_0j6 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6854_0_0v (fun _ => activeSpan131) n6854_0_0t6
private theorem n6854_0_0j7 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6854_0_0v (by simp) n6854_0_0t7
private theorem n6854_0_0j8 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6854_0_0v (by simp) n6854_0_0t8
private theorem n6854_0_0j9 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6854_0_0v (by simp) n6854_0_0t9
private theorem n6854_0_0j4 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6854_valid endpointValue6855_valid endpointPass6854_4
private theorem n6854_0_0j10 : SpanFeatureComponent (atomOwner ⟨6854,by decide⟩) 131 (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) (⟨17184459,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6854_valid endpointValue6855_valid endpointPass6854_10
theorem atomReplay6854 : Numerics.SpanFeatureBounds (atomOwner ⟨6854,by decide⟩) (atomSpan ⟨6854,by decide⟩) (atomLeft ⟨6854,by decide⟩) (atomRight ⟨6854,by decide⟩) := by
  have hs : atomSpan ⟨6854,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6854,by decide⟩ = (⟨29694459421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6854,by decide⟩ = (⟨17184459,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6854_0_0j0
  · exact n6854_0_0j1
  · exact n6854_0_0j2
  · exact n6854_0_0j3
  · exact n6854_0_0j4
  · exact n6854_0_0j5
  · exact n6854_0_0j6
  · exact n6854_0_0j7
  · exact n6854_0_0j8
  · exact n6854_0_0j9
  · exact n6854_0_0j10
private theorem n6855_0_0j0 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6855_0_0v (by simp) n6855_0_0t0
private theorem n6855_0_0j1 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6855_0_0v (by simp) n6855_0_0t1
private theorem n6855_0_0j2 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6855_0_0v (by simp) n6855_0_0t2
private theorem n6855_0_0j3 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6855_0_0v (by simp) n6855_0_0t3
private theorem n6855_0_0j5 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6855_0_0v (by simp) n6855_0_0t5
private theorem n6855_0_0j6 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6855_0_0v (fun _ => activeSpan131) n6855_0_0t6
private theorem n6855_0_0j7 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6855_0_0v (by simp) n6855_0_0t7
private theorem n6855_0_0j8 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6855_0_0v (by simp) n6855_0_0t8
private theorem n6855_0_0j9 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6855_0_0v (by simp) n6855_0_0t9
private theorem n6855_0_0j4 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6855_valid endpointValue6856_valid endpointPass6855_4
private theorem n6855_0_0j10 : SpanFeatureComponent (atomOwner ⟨6855,by decide⟩) 131 (⟨17184459,26214400,by decide,by decide⟩ : ℚ) (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6855_valid endpointValue6856_valid endpointPass6855_10
theorem atomReplay6855 : Numerics.SpanFeatureBounds (atomOwner ⟨6855,by decide⟩) (atomSpan ⟨6855,by decide⟩) (atomLeft ⟨6855,by decide⟩) (atomRight ⟨6855,by decide⟩) := by
  have hs : atomSpan ⟨6855,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6855,by decide⟩ = (⟨17184459,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6855,by decide⟩ = (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6855_0_0j0
  · exact n6855_0_0j1
  · exact n6855_0_0j2
  · exact n6855_0_0j3
  · exact n6855_0_0j4
  · exact n6855_0_0j5
  · exact n6855_0_0j6
  · exact n6855_0_0j7
  · exact n6855_0_0j8
  · exact n6855_0_0j9
  · exact n6855_0_0j10
private theorem n6856_0_0j0 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6856_0_0v (by simp) n6856_0_0t0
private theorem n6856_0_0j1 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6856_0_0v (by simp) n6856_0_0t1
private theorem n6856_0_0j2 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6856_0_0v (by simp) n6856_0_0t2
private theorem n6856_0_0j3 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6856_0_0v (by simp) n6856_0_0t3
private theorem n6856_0_0j5 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6856_0_0v (by simp) n6856_0_0t5
private theorem n6856_0_0j6 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6856_0_0v (fun _ => activeSpan131) n6856_0_0t6
private theorem n6856_0_0j7 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6856_0_0v (by simp) n6856_0_0t7
private theorem n6856_0_0j8 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6856_0_0v (by simp) n6856_0_0t8
private theorem n6856_0_0j9 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6856_0_0v (by simp) n6856_0_0t9
private theorem n6856_0_0j4 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6856_valid endpointValue6857_valid endpointPass6856_4
private theorem n6856_0_0j10 : SpanFeatureComponent (atomOwner ⟨6856,by decide⟩) 131 (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6856_valid endpointValue6857_valid endpointPass6856_10
theorem atomReplay6856 : Numerics.SpanFeatureBounds (atomOwner ⟨6856,by decide⟩) (atomSpan ⟨6856,by decide⟩) (atomLeft ⟨6856,by decide⟩) (atomRight ⟨6856,by decide⟩) := by
  have hs : atomSpan ⟨6856,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6856,by decide⟩ = (⟨29695032251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6856,by decide⟩ = (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6856_0_0j0
  · exact n6856_0_0j1
  · exact n6856_0_0j2
  · exact n6856_0_0j3
  · exact n6856_0_0j4
  · exact n6856_0_0j5
  · exact n6856_0_0j6
  · exact n6856_0_0j7
  · exact n6856_0_0j8
  · exact n6856_0_0j9
  · exact n6856_0_0j10
private theorem n6857_0_0j0 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6857_0_0v (by simp) n6857_0_0t0
private theorem n6857_0_0j1 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6857_0_0v (by simp) n6857_0_0t1
private theorem n6857_0_0j2 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6857_0_0v (by simp) n6857_0_0t2
private theorem n6857_0_0j3 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6857_0_0v (by simp) n6857_0_0t3
private theorem n6857_0_0j5 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6857_0_0v (by simp) n6857_0_0t5
private theorem n6857_0_0j6 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6857_0_0v (fun _ => activeSpan131) n6857_0_0t6
private theorem n6857_0_0j7 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6857_0_0v (by simp) n6857_0_0t7
private theorem n6857_0_0j8 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6857_0_0v (by simp) n6857_0_0t8
private theorem n6857_0_0j9 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6857_0_0v (by simp) n6857_0_0t9
private theorem n6857_0_0j4 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6857_valid endpointValue6858_valid endpointPass6857_4
private theorem n6857_0_0j10 : SpanFeatureComponent (atomOwner ⟨6857,by decide⟩) 131 (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6857_valid endpointValue6858_valid endpointPass6857_10
theorem atomReplay6857 : Numerics.SpanFeatureBounds (atomOwner ⟨6857,by decide⟩) (atomSpan ⟨6857,by decide⟩) (atomLeft ⟨6857,by decide⟩) (atomRight ⟨6857,by decide⟩) := by
  have hs : atomSpan ⟨6857,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6857,by decide⟩ = (⟨3711915089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6857,by decide⟩ = (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6857_0_0j0
  · exact n6857_0_0j1
  · exact n6857_0_0j2
  · exact n6857_0_0j3
  · exact n6857_0_0j4
  · exact n6857_0_0j5
  · exact n6857_0_0j6
  · exact n6857_0_0j7
  · exact n6857_0_0j8
  · exact n6857_0_0j9
  · exact n6857_0_0j10
private theorem n6858_0_0j0 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6858_0_0v (by simp) n6858_0_0t0
private theorem n6858_0_0j1 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6858_0_0v (by simp) n6858_0_0t1
private theorem n6858_0_0j2 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6858_0_0v (by simp) n6858_0_0t2
private theorem n6858_0_0j3 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6858_0_0v (by simp) n6858_0_0t3
private theorem n6858_0_0j5 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6858_0_0v (by simp) n6858_0_0t5
private theorem n6858_0_0j6 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6858_0_0v (fun _ => activeSpan131) n6858_0_0t6
private theorem n6858_0_0j7 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6858_0_0v (by simp) n6858_0_0t7
private theorem n6858_0_0j8 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6858_0_0v (by simp) n6858_0_0t8
private theorem n6858_0_0j9 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6858_0_0v (by simp) n6858_0_0t9
private theorem n6858_0_0j4 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6858_valid endpointValue6859_valid endpointPass6858_4
private theorem n6858_0_0j10 : SpanFeatureComponent (atomOwner ⟨6858,by decide⟩) 131 (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) (⟨906247,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6858_valid endpointValue6859_valid endpointPass6858_10
theorem atomReplay6858 : Numerics.SpanFeatureBounds (atomOwner ⟨6858,by decide⟩) (atomSpan ⟨6858,by decide⟩) (atomLeft ⟨6858,by decide⟩) (atomRight ⟨6858,by decide⟩) := by
  have hs : atomSpan ⟨6858,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6858,by decide⟩ = (⟨1099837427,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6858,by decide⟩ = (⟨906247,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6858_0_0j0
  · exact n6858_0_0j1
  · exact n6858_0_0j2
  · exact n6858_0_0j3
  · exact n6858_0_0j4
  · exact n6858_0_0j5
  · exact n6858_0_0j6
  · exact n6858_0_0j7
  · exact n6858_0_0j8
  · exact n6858_0_0j9
  · exact n6858_0_0j10
private theorem n6859_0_0j0 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6859_0_0v (by simp) n6859_0_0t0
private theorem n6859_0_0j1 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6859_0_0v (by simp) n6859_0_0t1
private theorem n6859_0_0j2 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6859_0_0v (by simp) n6859_0_0t2
private theorem n6859_0_0j3 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6859_0_0v (by simp) n6859_0_0t3
private theorem n6859_0_0j5 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6859_0_0v (by simp) n6859_0_0t5
private theorem n6859_0_0j6 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6859_0_0v (fun _ => activeSpan131) n6859_0_0t6
private theorem n6859_0_0j7 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6859_0_0v (by simp) n6859_0_0t7
private theorem n6859_0_0j8 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6859_0_0v (by simp) n6859_0_0t8
private theorem n6859_0_0j9 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6859_0_0v (by simp) n6859_0_0t9
private theorem n6859_0_0j4 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6859_valid endpointValue6860_valid endpointPass6859_4
private theorem n6859_0_0j10 : SpanFeatureComponent (atomOwner ⟨6859,by decide⟩) 131 (⟨906247,1382400,by decide,by decide⟩ : ℚ) (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6859_valid endpointValue6860_valid endpointPass6859_10
theorem atomReplay6859 : Numerics.SpanFeatureBounds (atomOwner ⟨6859,by decide⟩) (atomSpan ⟨6859,by decide⟩) (atomLeft ⟨6859,by decide⟩) (atomRight ⟨6859,by decide⟩) := by
  have hs : atomSpan ⟨6859,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6859,by decide⟩ = (⟨906247,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6859,by decide⟩ = (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6859_0_0j0
  · exact n6859_0_0j1
  · exact n6859_0_0j2
  · exact n6859_0_0j3
  · exact n6859_0_0j4
  · exact n6859_0_0j5
  · exact n6859_0_0j6
  · exact n6859_0_0j7
  · exact n6859_0_0j8
  · exact n6859_0_0j9
  · exact n6859_0_0j10
private theorem n6860_0_0j0 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6860_0_0v (by simp) n6860_0_0t0
private theorem n6860_0_0j1 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6860_0_0v (by simp) n6860_0_0t1
private theorem n6860_0_0j2 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6860_0_0v (by simp) n6860_0_0t2
private theorem n6860_0_0j3 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6860_0_0v (by simp) n6860_0_0t3
private theorem n6860_0_0j5 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6860_0_0v (by simp) n6860_0_0t5
private theorem n6860_0_0j6 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6860_0_0v (fun _ => activeSpan131) n6860_0_0t6
private theorem n6860_0_0j7 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6860_0_0v (by simp) n6860_0_0t7
private theorem n6860_0_0j8 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6860_0_0v (by simp) n6860_0_0t8
private theorem n6860_0_0j9 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6860_0_0v (by simp) n6860_0_0t9
private theorem n6860_0_0j4 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6860_valid endpointValue6861_valid endpointPass6860_4
private theorem n6860_0_0j10 : SpanFeatureComponent (atomOwner ⟨6860,by decide⟩) 131 (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) (⟨137483741,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6860_valid endpointValue6861_valid endpointPass6860_10
theorem atomReplay6860 : Numerics.SpanFeatureBounds (atomOwner ⟨6860,by decide⟩) (atomSpan ⟨6860,by decide⟩) (atomLeft ⟨6860,by decide⟩) (atomRight ⟨6860,by decide⟩) := by
  have hs : atomSpan ⟨6860,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6860,by decide⟩ = (⟨29696194207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6860,by decide⟩ = (⟨137483741,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6860_0_0j0
  · exact n6860_0_0j1
  · exact n6860_0_0j2
  · exact n6860_0_0j3
  · exact n6860_0_0j4
  · exact n6860_0_0j5
  · exact n6860_0_0j6
  · exact n6860_0_0j7
  · exact n6860_0_0j8
  · exact n6860_0_0j9
  · exact n6860_0_0j10
private theorem n6861_0_0j0 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6861_0_0v (by simp) n6861_0_0t0
private theorem n6861_0_0j1 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6861_0_0v (by simp) n6861_0_0t1
private theorem n6861_0_0j2 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6861_0_0v (by simp) n6861_0_0t2
private theorem n6861_0_0j3 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6861_0_0v (by simp) n6861_0_0t3
private theorem n6861_0_0j5 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6861_0_0v (by simp) n6861_0_0t5
private theorem n6861_0_0j6 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6861_0_0v (fun _ => activeSpan131) n6861_0_0t6
private theorem n6861_0_0j7 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6861_0_0v (by simp) n6861_0_0t7
private theorem n6861_0_0j8 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6861_0_0v (by simp) n6861_0_0t8
private theorem n6861_0_0j9 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6861_0_0v (by simp) n6861_0_0t9
private theorem n6861_0_0j4 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6861_valid endpointValue6862_valid endpointPass6861_4
private theorem n6861_0_0j10 : SpanFeatureComponent (atomOwner ⟨6861,by decide⟩) 131 (⟨137483741,209715200,by decide,by decide⟩ : ℚ) (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6861_valid endpointValue6862_valid endpointPass6861_10
theorem atomReplay6861 : Numerics.SpanFeatureBounds (atomOwner ⟨6861,by decide⟩) (atomSpan ⟨6861,by decide⟩) (atomLeft ⟨6861,by decide⟩) (atomRight ⟨6861,by decide⟩) := by
  have hs : atomSpan ⟨6861,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6861,by decide⟩ = (⟨137483741,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6861,by decide⟩ = (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6861_0_0j0
  · exact n6861_0_0j1
  · exact n6861_0_0j2
  · exact n6861_0_0j3
  · exact n6861_0_0j4
  · exact n6861_0_0j5
  · exact n6861_0_0j6
  · exact n6861_0_0j7
  · exact n6861_0_0j8
  · exact n6861_0_0j9
  · exact n6861_0_0j10
private theorem n6862_0_0j0 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6862_0_0v (by simp) n6862_0_0t0
private theorem n6862_0_0j1 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6862_0_0v (by simp) n6862_0_0t1
private theorem n6862_0_0j2 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6862_0_0v (by simp) n6862_0_0t2
private theorem n6862_0_0j3 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6862_0_0v (by simp) n6862_0_0t3
private theorem n6862_0_0j5 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6862_0_0v (by simp) n6862_0_0t5
private theorem n6862_0_0j6 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6862_0_0v (fun _ => activeSpan131) n6862_0_0t6
private theorem n6862_0_0j7 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6862_0_0v (by simp) n6862_0_0t7
private theorem n6862_0_0j8 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6862_0_0v (by simp) n6862_0_0t8
private theorem n6862_0_0j9 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6862_0_0v (by simp) n6862_0_0t9
private theorem n6862_0_0j4 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6862_valid endpointValue6863_valid endpointPass6862_4
private theorem n6862_0_0j10 : SpanFeatureComponent (atomOwner ⟨6862,by decide⟩) 131 (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) (⟨464016871,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6862_valid endpointValue6863_valid endpointPass6862_10
theorem atomReplay6862 : Numerics.SpanFeatureBounds (atomOwner ⟨6862,by decide⟩) (atomSpan ⟨6862,by decide⟩) (atomLeft ⟨6862,by decide⟩) (atomRight ⟨6862,by decide⟩) := by
  have hs : atomSpan ⟨6862,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6862,by decide⟩ = (⟨29696783237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6862,by decide⟩ = (⟨464016871,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6862_0_0j0
  · exact n6862_0_0j1
  · exact n6862_0_0j2
  · exact n6862_0_0j3
  · exact n6862_0_0j4
  · exact n6862_0_0j5
  · exact n6862_0_0j6
  · exact n6862_0_0j7
  · exact n6862_0_0j8
  · exact n6862_0_0j9
  · exact n6862_0_0j10
private theorem n6863_0_0j0 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6863_0_0v (by simp) n6863_0_0t0
private theorem n6863_0_0j1 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6863_0_0v (by simp) n6863_0_0t1
private theorem n6863_0_0j2 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6863_0_0v (by simp) n6863_0_0t2
private theorem n6863_0_0j3 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6863_0_0v (by simp) n6863_0_0t3
private theorem n6863_0_0j5 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6863_0_0v (by simp) n6863_0_0t5
private theorem n6863_0_0j6 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6863_0_0v (fun _ => activeSpan131) n6863_0_0t6
private theorem n6863_0_0j7 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6863_0_0v (by simp) n6863_0_0t7
private theorem n6863_0_0j8 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6863_0_0v (by simp) n6863_0_0t8
private theorem n6863_0_0j9 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6863_0_0v (by simp) n6863_0_0t9
private theorem n6863_0_0j4 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6863_valid endpointValue6864_valid endpointPass6863_4
private theorem n6863_0_0j10 : SpanFeatureComponent (atomOwner ⟨6863,by decide⟩) 131 (⟨464016871,707788800,by decide,by decide⟩ : ℚ) (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6863_valid endpointValue6864_valid endpointPass6863_10
theorem atomReplay6863 : Numerics.SpanFeatureBounds (atomOwner ⟨6863,by decide⟩) (atomSpan ⟨6863,by decide⟩) (atomLeft ⟨6863,by decide⟩) (atomRight ⟨6863,by decide⟩) := by
  have hs : atomSpan ⟨6863,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6863,by decide⟩ = (⟨464016871,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6863,by decide⟩ = (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6863_0_0j0
  · exact n6863_0_0j1
  · exact n6863_0_0j2
  · exact n6863_0_0j3
  · exact n6863_0_0j4
  · exact n6863_0_0j5
  · exact n6863_0_0j6
  · exact n6863_0_0j7
  · exact n6863_0_0j8
  · exact n6863_0_0j9
  · exact n6863_0_0j10
private theorem n6864_0_0j0 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6864_0_0v (by simp) n6864_0_0t0
private theorem n6864_0_0j1 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6864_0_0v (by simp) n6864_0_0t1
private theorem n6864_0_0j2 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6864_0_0v (by simp) n6864_0_0t2
private theorem n6864_0_0j3 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6864_0_0v (by simp) n6864_0_0t3
private theorem n6864_0_0j5 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6864_0_0v (by simp) n6864_0_0t5
private theorem n6864_0_0j6 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6864_0_0v (fun _ => activeSpan131) n6864_0_0t6
private theorem n6864_0_0j7 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6864_0_0v (by simp) n6864_0_0t7
private theorem n6864_0_0j8 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6864_0_0v (by simp) n6864_0_0t8
private theorem n6864_0_0j9 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6864_0_0v (by simp) n6864_0_0t9
private theorem n6864_0_0j4 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6864_valid endpointValue6865_valid endpointPass6864_4
private theorem n6864_0_0j10 : SpanFeatureComponent (atomOwner ⟨6864,by decide⟩) 131 (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6864_valid endpointValue6865_valid endpointPass6864_10
theorem atomReplay6864 : Numerics.SpanFeatureBounds (atomOwner ⟨6864,by decide⟩) (atomSpan ⟨6864,by decide⟩) (atomLeft ⟨6864,by decide⟩) (atomRight ⟨6864,by decide⟩) := by
  have hs : atomSpan ⟨6864,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6864,by decide⟩ = (⟨1099902873,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6864,by decide⟩ = (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6864_0_0j0
  · exact n6864_0_0j1
  · exact n6864_0_0j2
  · exact n6864_0_0j3
  · exact n6864_0_0j4
  · exact n6864_0_0j5
  · exact n6864_0_0j6
  · exact n6864_0_0j7
  · exact n6864_0_0j8
  · exact n6864_0_0j9
  · exact n6864_0_0j10
private theorem n6865_0_0j0 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6865_0_0v (by simp) n6865_0_0t0
private theorem n6865_0_0j1 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6865_0_0v (by simp) n6865_0_0t1
private theorem n6865_0_0j2 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6865_0_0v (by simp) n6865_0_0t2
private theorem n6865_0_0j3 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6865_0_0v (by simp) n6865_0_0t3
private theorem n6865_0_0j5 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6865_0_0v (by simp) n6865_0_0t5
private theorem n6865_0_0j6 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6865_0_0v (fun _ => activeSpan131) n6865_0_0t6
private theorem n6865_0_0j7 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6865_0_0v (by simp) n6865_0_0t7
private theorem n6865_0_0j8 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6865_0_0v (by simp) n6865_0_0t8
private theorem n6865_0_0j9 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6865_0_0v (by simp) n6865_0_0t9
private theorem n6865_0_0j4 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6865_valid endpointValue6866_valid endpointPass6865_4
private theorem n6865_0_0j10 : SpanFeatureComponent (atomOwner ⟨6865,by decide⟩) 131 (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6865_valid endpointValue6866_valid endpointPass6865_10
theorem atomReplay6865 : Numerics.SpanFeatureBounds (atomOwner ⟨6865,by decide⟩) (atomSpan ⟨6865,by decide⟩) (atomLeft ⟨6865,by decide⟩) (atomRight ⟨6865,by decide⟩) := by
  have hs : atomSpan ⟨6865,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6865,by decide⟩ = (⟨3712209589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6865,by decide⟩ = (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6865_0_0j0
  · exact n6865_0_0j1
  · exact n6865_0_0j2
  · exact n6865_0_0j3
  · exact n6865_0_0j4
  · exact n6865_0_0j5
  · exact n6865_0_0j6
  · exact n6865_0_0j7
  · exact n6865_0_0j8
  · exact n6865_0_0j9
  · exact n6865_0_0j10
private theorem n6866_0_0j0 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6866_0_0v (by simp) n6866_0_0t0
private theorem n6866_0_0j1 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6866_0_0v (by simp) n6866_0_0t1
private theorem n6866_0_0j2 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6866_0_0v (by simp) n6866_0_0t2
private theorem n6866_0_0j3 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6866_0_0v (by simp) n6866_0_0t3
private theorem n6866_0_0j5 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6866_0_0v (by simp) n6866_0_0t5
private theorem n6866_0_0j6 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6866_0_0v (fun _ => activeSpan131) n6866_0_0t6
private theorem n6866_0_0j7 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6866_0_0v (by simp) n6866_0_0t7
private theorem n6866_0_0j8 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6866_0_0v (by simp) n6866_0_0t8
private theorem n6866_0_0j9 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6866_0_0v (by simp) n6866_0_0t9
private theorem n6866_0_0j4 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6866_valid endpointValue6867_valid endpointPass6866_4
private theorem n6866_0_0j10 : SpanFeatureComponent (atomOwner ⟨6866,by decide⟩) 131 (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) (⟨2148313,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6866_valid endpointValue6867_valid endpointPass6866_10
theorem atomReplay6866 : Numerics.SpanFeatureBounds (atomOwner ⟨6866,by decide⟩) (atomSpan ⟨6866,by decide⟩) (atomLeft ⟨6866,by decide⟩) (atomRight ⟨6866,by decide⟩) := by
  have hs : atomSpan ⟨6866,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6866,by decide⟩ = (⟨29697977161,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6866,by decide⟩ = (⟨2148313,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6866_0_0j0
  · exact n6866_0_0j1
  · exact n6866_0_0j2
  · exact n6866_0_0j3
  · exact n6866_0_0j4
  · exact n6866_0_0j5
  · exact n6866_0_0j6
  · exact n6866_0_0j7
  · exact n6866_0_0j8
  · exact n6866_0_0j9
  · exact n6866_0_0j10
private theorem n6867_0_0j0 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6867_0_0v (by simp) n6867_0_0t0
private theorem n6867_0_0j1 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6867_0_0v (by simp) n6867_0_0t1
private theorem n6867_0_0j2 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6867_0_0v (by simp) n6867_0_0t2
private theorem n6867_0_0j3 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6867_0_0v (by simp) n6867_0_0t3
private theorem n6867_0_0j5 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6867_0_0v (by simp) n6867_0_0t5
private theorem n6867_0_0j6 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6867_0_0v (fun _ => activeSpan131) n6867_0_0t6
private theorem n6867_0_0j7 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6867_0_0v (by simp) n6867_0_0t7
private theorem n6867_0_0j8 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6867_0_0v (by simp) n6867_0_0t8
private theorem n6867_0_0j9 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6867_0_0v (by simp) n6867_0_0t9
private theorem n6867_0_0j4 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6867_valid endpointValue6868_valid endpointPass6867_4
private theorem n6867_0_0j10 : SpanFeatureComponent (atomOwner ⟨6867,by decide⟩) 131 (⟨2148313,3276800,by decide,by decide⟩ : ℚ) (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6867_valid endpointValue6868_valid endpointPass6867_10
theorem atomReplay6867 : Numerics.SpanFeatureBounds (atomOwner ⟨6867,by decide⟩) (atomSpan ⟨6867,by decide⟩) (atomLeft ⟨6867,by decide⟩) (atomRight ⟨6867,by decide⟩) := by
  have hs : atomSpan ⟨6867,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6867,by decide⟩ = (⟨2148313,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6867,by decide⟩ = (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6867_0_0j0
  · exact n6867_0_0j1
  · exact n6867_0_0j2
  · exact n6867_0_0j3
  · exact n6867_0_0j4
  · exact n6867_0_0j5
  · exact n6867_0_0j6
  · exact n6867_0_0j7
  · exact n6867_0_0j8
  · exact n6867_0_0j9
  · exact n6867_0_0j10
private theorem n6868_0_0j0 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6868_0_0v (by simp) n6868_0_0t0
private theorem n6868_0_0j1 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6868_0_0v (by simp) n6868_0_0t1
private theorem n6868_0_0j2 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6868_0_0v (by simp) n6868_0_0t2
private theorem n6868_0_0j3 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6868_0_0v (by simp) n6868_0_0t3
private theorem n6868_0_0j5 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6868_0_0v (by simp) n6868_0_0t5
private theorem n6868_0_0j6 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6868_0_0v (fun _ => activeSpan131) n6868_0_0t6
private theorem n6868_0_0j7 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6868_0_0v (by simp) n6868_0_0t7
private theorem n6868_0_0j8 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6868_0_0v (by simp) n6868_0_0t8
private theorem n6868_0_0j9 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6868_0_0v (by simp) n6868_0_0t9
private theorem n6868_0_0j4 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6868_valid endpointValue6869_valid endpointPass6868_4
private theorem n6868_0_0j10 : SpanFeatureComponent (atomOwner ⟨6868,by decide⟩) 131 (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6868_valid endpointValue6869_valid endpointPass6868_10
theorem atomReplay6868 : Numerics.SpanFeatureBounds (atomOwner ⟨6868,by decide⟩) (atomSpan ⟨6868,by decide⟩) (atomLeft ⟨6868,by decide⟩) (atomRight ⟨6868,by decide⟩) := by
  have hs : atomSpan ⟨6868,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6868,by decide⟩ = (⟨29698581959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6868,by decide⟩ = (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6868_0_0j0
  · exact n6868_0_0j1
  · exact n6868_0_0j2
  · exact n6868_0_0j3
  · exact n6868_0_0j4
  · exact n6868_0_0j5
  · exact n6868_0_0j6
  · exact n6868_0_0j7
  · exact n6868_0_0j8
  · exact n6868_0_0j9
  · exact n6868_0_0j10
private theorem n6869_0_0j0 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6869_0_0v (by simp) n6869_0_0t0
private theorem n6869_0_0j1 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6869_0_0v (by simp) n6869_0_0t1
private theorem n6869_0_0j2 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6869_0_0v (by simp) n6869_0_0t2
private theorem n6869_0_0j3 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6869_0_0v (by simp) n6869_0_0t3
private theorem n6869_0_0j5 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6869_0_0v (by simp) n6869_0_0t5
private theorem n6869_0_0j6 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6869_0_0v (fun _ => activeSpan131) n6869_0_0t6
private theorem n6869_0_0j7 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6869_0_0v (by simp) n6869_0_0t7
private theorem n6869_0_0j8 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6869_0_0v (by simp) n6869_0_0t8
private theorem n6869_0_0j9 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6869_0_0v (by simp) n6869_0_0t9
private theorem n6869_0_0j4 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6869_valid endpointValue6870_valid endpointPass6869_4
private theorem n6869_0_0j10 : SpanFeatureComponent (atomOwner ⟨6869,by decide⟩) 131 (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6869_valid endpointValue6870_valid endpointPass6869_10
theorem atomReplay6869 : Numerics.SpanFeatureBounds (atomOwner ⟨6869,by decide⟩) (atomSpan ⟨6869,by decide⟩) (atomLeft ⟨6869,by decide⟩) (atomRight ⟨6869,by decide⟩) := by
  have hs : atomSpan ⟨6869,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6869,by decide⟩ = (⟨3712360787,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6869,by decide⟩ = (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6869_0_0j0
  · exact n6869_0_0j1
  · exact n6869_0_0j2
  · exact n6869_0_0j3
  · exact n6869_0_0j4
  · exact n6869_0_0j5
  · exact n6869_0_0j6
  · exact n6869_0_0j7
  · exact n6869_0_0j8
  · exact n6869_0_0j9
  · exact n6869_0_0j10
private theorem n6870_0_0j0 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6870_0_0v (by simp) n6870_0_0t0
private theorem n6870_0_0j1 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6870_0_0v (by simp) n6870_0_0t1
private theorem n6870_0_0j2 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6870_0_0v (by simp) n6870_0_0t2
private theorem n6870_0_0j3 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6870_0_0v (by simp) n6870_0_0t3
private theorem n6870_0_0j5 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6870_0_0v (by simp) n6870_0_0t5
private theorem n6870_0_0j6 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6870_0_0v (fun _ => activeSpan131) n6870_0_0t6
private theorem n6870_0_0j7 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6870_0_0v (by simp) n6870_0_0t7
private theorem n6870_0_0j8 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6870_0_0v (by simp) n6870_0_0t8
private theorem n6870_0_0j9 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6870_0_0v (by simp) n6870_0_0t9
private theorem n6870_0_0j4 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6870_valid endpointValue6871_valid endpointPass6870_4
private theorem n6870_0_0j10 : SpanFeatureComponent (atomOwner ⟨6870,by decide⟩) 131 (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) (⟨464054669,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6870_valid endpointValue6871_valid endpointPass6870_10
theorem atomReplay6870 : Numerics.SpanFeatureBounds (atomOwner ⟨6870,by decide⟩) (atomSpan ⟨6870,by decide⟩) (atomLeft ⟨6870,by decide⟩) (atomRight ⟨6870,by decide⟩) := by
  have hs : atomSpan ⟨6870,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6870,by decide⟩ = (⟨1099970071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6870,by decide⟩ = (⟨464054669,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6870_0_0j0
  · exact n6870_0_0j1
  · exact n6870_0_0j2
  · exact n6870_0_0j3
  · exact n6870_0_0j4
  · exact n6870_0_0j5
  · exact n6870_0_0j6
  · exact n6870_0_0j7
  · exact n6870_0_0j8
  · exact n6870_0_0j9
  · exact n6870_0_0j10
private theorem n6871_0_0j0 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6871_0_0v (by simp) n6871_0_0t0
private theorem n6871_0_0j1 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6871_0_0v (by simp) n6871_0_0t1
private theorem n6871_0_0j2 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6871_0_0v (by simp) n6871_0_0t2
private theorem n6871_0_0j3 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6871_0_0v (by simp) n6871_0_0t3
private theorem n6871_0_0j5 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6871_0_0v (by simp) n6871_0_0t5
private theorem n6871_0_0j6 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6871_0_0v (fun _ => activeSpan131) n6871_0_0t6
private theorem n6871_0_0j7 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6871_0_0v (by simp) n6871_0_0t7
private theorem n6871_0_0j8 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6871_0_0v (by simp) n6871_0_0t8
private theorem n6871_0_0j9 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6871_0_0v (by simp) n6871_0_0t9
private theorem n6871_0_0j4 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6871_valid endpointValue6872_valid endpointPass6871_4
private theorem n6871_0_0j10 : SpanFeatureComponent (atomOwner ⟨6871,by decide⟩) 131 (⟨464054669,707788800,by decide,by decide⟩ : ℚ) (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6871_valid endpointValue6872_valid endpointPass6871_10
theorem atomReplay6871 : Numerics.SpanFeatureBounds (atomOwner ⟨6871,by decide⟩) (atomSpan ⟨6871,by decide⟩) (atomLeft ⟨6871,by decide⟩) (atomRight ⟨6871,by decide⟩) := by
  have hs : atomSpan ⟨6871,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6871,by decide⟩ = (⟨464054669,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6871,by decide⟩ = (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6871_0_0j0
  · exact n6871_0_0j1
  · exact n6871_0_0j2
  · exact n6871_0_0j3
  · exact n6871_0_0j4
  · exact n6871_0_0j5
  · exact n6871_0_0j6
  · exact n6871_0_0j7
  · exact n6871_0_0j8
  · exact n6871_0_0j9
  · exact n6871_0_0j10
private theorem n6872_0_0j0 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6872_0_0v (by simp) n6872_0_0t0
private theorem n6872_0_0j1 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6872_0_0v (by simp) n6872_0_0t1
private theorem n6872_0_0j2 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6872_0_0v (by simp) n6872_0_0t2
private theorem n6872_0_0j3 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6872_0_0v (by simp) n6872_0_0t3
private theorem n6872_0_0j5 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6872_0_0v (by simp) n6872_0_0t5
private theorem n6872_0_0j6 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6872_0_0v (fun _ => activeSpan131) n6872_0_0t6
private theorem n6872_0_0j7 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6872_0_0v (by simp) n6872_0_0t7
private theorem n6872_0_0j8 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6872_0_0v (by simp) n6872_0_0t8
private theorem n6872_0_0j9 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6872_0_0v (by simp) n6872_0_0t9
private theorem n6872_0_0j4 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6872_valid endpointValue6873_valid endpointPass6872_4
private theorem n6872_0_0j10 : SpanFeatureComponent (atomOwner ⟨6872,by decide⟩) 131 (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) (⟨137500539,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6872_valid endpointValue6873_valid endpointPass6872_10
theorem atomReplay6872 : Numerics.SpanFeatureBounds (atomOwner ⟨6872,by decide⟩) (atomSpan ⟨6872,by decide⟩) (atomLeft ⟨6872,by decide⟩) (atomRight ⟨6872,by decide⟩) := by
  have hs : atomSpan ⟨6872,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6872,by decide⟩ = (⟨29699806987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6872,by decide⟩ = (⟨137500539,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6872_0_0j0
  · exact n6872_0_0j1
  · exact n6872_0_0j2
  · exact n6872_0_0j3
  · exact n6872_0_0j4
  · exact n6872_0_0j5
  · exact n6872_0_0j6
  · exact n6872_0_0j7
  · exact n6872_0_0j8
  · exact n6872_0_0j9
  · exact n6872_0_0j10
private theorem n6873_0_0j0 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6873_0_0v (by simp) n6873_0_0t0
private theorem n6873_0_0j1 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6873_0_0v (by simp) n6873_0_0t1
private theorem n6873_0_0j2 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6873_0_0v (by simp) n6873_0_0t2
private theorem n6873_0_0j3 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6873_0_0v (by simp) n6873_0_0t3
private theorem n6873_0_0j5 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6873_0_0v (by simp) n6873_0_0t5
private theorem n6873_0_0j6 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6873_0_0v (fun _ => activeSpan131) n6873_0_0t6
private theorem n6873_0_0j7 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6873_0_0v (by simp) n6873_0_0t7
private theorem n6873_0_0j8 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6873_0_0v (by simp) n6873_0_0t8
private theorem n6873_0_0j9 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6873_0_0v (by simp) n6873_0_0t9
private theorem n6873_0_0j4 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6873_valid endpointValue6874_valid endpointPass6873_4
private theorem n6873_0_0j10 : SpanFeatureComponent (atomOwner ⟨6873,by decide⟩) 131 (⟨137500539,209715200,by decide,by decide⟩ : ℚ) (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6873_valid endpointValue6874_valid endpointPass6873_10
theorem atomReplay6873 : Numerics.SpanFeatureBounds (atomOwner ⟨6873,by decide⟩) (atomSpan ⟨6873,by decide⟩) (atomLeft ⟨6873,by decide⟩) (atomRight ⟨6873,by decide⟩) := by
  have hs : atomSpan ⟨6873,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6873,by decide⟩ = (⟨137500539,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6873,by decide⟩ = (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6873_0_0j0
  · exact n6873_0_0j1
  · exact n6873_0_0j2
  · exact n6873_0_0j3
  · exact n6873_0_0j4
  · exact n6873_0_0j5
  · exact n6873_0_0j6
  · exact n6873_0_0j7
  · exact n6873_0_0j8
  · exact n6873_0_0j9
  · exact n6873_0_0j10
private theorem n6874_0_0j0 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6874_0_0v (by simp) n6874_0_0t0
private theorem n6874_0_0j1 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6874_0_0v (by simp) n6874_0_0t1
private theorem n6874_0_0j2 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6874_0_0v (by simp) n6874_0_0t2
private theorem n6874_0_0j3 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6874_0_0v (by simp) n6874_0_0t3
private theorem n6874_0_0j5 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6874_0_0v (by simp) n6874_0_0t5
private theorem n6874_0_0j6 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6874_0_0v (fun _ => activeSpan131) n6874_0_0t6
private theorem n6874_0_0j7 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6874_0_0v (by simp) n6874_0_0t7
private theorem n6874_0_0j8 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6874_0_0v (by simp) n6874_0_0t8
private theorem n6874_0_0j9 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6874_0_0v (by simp) n6874_0_0t9
private theorem n6874_0_0j4 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6874_valid endpointValue6875_valid endpointPass6874_4
private theorem n6874_0_0j10 : SpanFeatureComponent (atomOwner ⟨6874,by decide⟩) 131 (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) (⟨7251157,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6874_valid endpointValue6875_valid endpointPass6874_10
theorem atomReplay6874 : Numerics.SpanFeatureBounds (atomOwner ⟨6874,by decide⟩) (atomSpan ⟨6874,by decide⟩) (atomLeft ⟨6874,by decide⟩) (atomRight ⟨6874,by decide⟩) := by
  have hs : atomSpan ⟨6874,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6874,by decide⟩ = (⟨29700427121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6874,by decide⟩ = (⟨7251157,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6874_0_0j0
  · exact n6874_0_0j1
  · exact n6874_0_0j2
  · exact n6874_0_0j3
  · exact n6874_0_0j4
  · exact n6874_0_0j5
  · exact n6874_0_0j6
  · exact n6874_0_0j7
  · exact n6874_0_0j8
  · exact n6874_0_0j9
  · exact n6874_0_0j10
private theorem n6875_0_0j0 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6875_0_0v (by simp) n6875_0_0t0
private theorem n6875_0_0j1 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6875_0_0v (by simp) n6875_0_0t1
private theorem n6875_0_0j2 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6875_0_0v (by simp) n6875_0_0t2
private theorem n6875_0_0j3 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6875_0_0v (by simp) n6875_0_0t3
private theorem n6875_0_0j5 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6875_0_0v (by simp) n6875_0_0t5
private theorem n6875_0_0j6 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6875_0_0v (fun _ => activeSpan131) n6875_0_0t6
private theorem n6875_0_0j7 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6875_0_0v (by simp) n6875_0_0t7
private theorem n6875_0_0j8 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6875_0_0v (by simp) n6875_0_0t8
private theorem n6875_0_0j9 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6875_0_0v (by simp) n6875_0_0t9
private theorem n6875_0_0j4 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6875_valid endpointValue6876_valid endpointPass6875_4
private theorem n6875_0_0j10 : SpanFeatureComponent (atomOwner ⟨6875,by decide⟩) 131 (⟨7251157,11059200,by decide,by decide⟩ : ℚ) (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6875_valid endpointValue6876_valid endpointPass6875_10
theorem atomReplay6875 : Numerics.SpanFeatureBounds (atomOwner ⟨6875,by decide⟩) (atomSpan ⟨6875,by decide⟩) (atomLeft ⟨6875,by decide⟩) (atomRight ⟨6875,by decide⟩) := by
  have hs : atomSpan ⟨6875,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6875,by decide⟩ = (⟨7251157,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6875,by decide⟩ = (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6875_0_0j0
  · exact n6875_0_0j1
  · exact n6875_0_0j2
  · exact n6875_0_0j3
  · exact n6875_0_0j4
  · exact n6875_0_0j5
  · exact n6875_0_0j6
  · exact n6875_0_0j7
  · exact n6875_0_0j8
  · exact n6875_0_0j9
  · exact n6875_0_0j10
private theorem n6876_0_0j0 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6876_0_0v (by simp) n6876_0_0t0
private theorem n6876_0_0j1 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6876_0_0v (by simp) n6876_0_0t1
private theorem n6876_0_0j2 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6876_0_0v (by simp) n6876_0_0t2
private theorem n6876_0_0j3 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6876_0_0v (by simp) n6876_0_0t3
private theorem n6876_0_0j5 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6876_0_0v (by simp) n6876_0_0t5
private theorem n6876_0_0j6 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6876_0_0v (fun _ => activeSpan131) n6876_0_0t6
private theorem n6876_0_0j7 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6876_0_0v (by simp) n6876_0_0t7
private theorem n6876_0_0j8 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6876_0_0v (by simp) n6876_0_0t8
private theorem n6876_0_0j9 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6876_0_0v (by simp) n6876_0_0t9
private theorem n6876_0_0j4 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6876_valid endpointValue6877_valid endpointPass6876_4
private theorem n6876_0_0j10 : SpanFeatureComponent (atomOwner ⟨6876,by decide⟩) 131 (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6876_valid endpointValue6877_valid endpointPass6876_10
theorem atomReplay6876 : Numerics.SpanFeatureBounds (atomOwner ⟨6876,by decide⟩) (atomSpan ⟨6876,by decide⟩) (atomLeft ⟨6876,by decide⟩) (atomRight ⟨6876,by decide⟩) := by
  have hs : atomSpan ⟨6876,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6876,by decide⟩ = (⟨1100038973,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6876,by decide⟩ = (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6876_0_0j0
  · exact n6876_0_0j1
  · exact n6876_0_0j2
  · exact n6876_0_0j3
  · exact n6876_0_0j4
  · exact n6876_0_0j5
  · exact n6876_0_0j6
  · exact n6876_0_0j7
  · exact n6876_0_0j8
  · exact n6876_0_0j9
  · exact n6876_0_0j10
private theorem n6877_0_0j0 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6877_0_0v (by simp) n6877_0_0t0
private theorem n6877_0_0j1 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6877_0_0v (by simp) n6877_0_0t1
private theorem n6877_0_0j2 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6877_0_0v (by simp) n6877_0_0t2
private theorem n6877_0_0j3 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6877_0_0v (by simp) n6877_0_0t3
private theorem n6877_0_0j5 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6877_0_0v (by simp) n6877_0_0t5
private theorem n6877_0_0j6 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6877_0_0v (fun _ => activeSpan131) n6877_0_0t6
private theorem n6877_0_0j7 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6877_0_0v (by simp) n6877_0_0t7
private theorem n6877_0_0j8 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6877_0_0v (by simp) n6877_0_0t8
private theorem n6877_0_0j9 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6877_0_0v (by simp) n6877_0_0t9
private theorem n6877_0_0j4 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6877_valid endpointValue6878_valid endpointPass6877_4
private theorem n6877_0_0j10 : SpanFeatureComponent (atomOwner ⟨6877,by decide⟩) 131 (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6877_valid endpointValue6878_valid endpointPass6877_10
theorem atomReplay6877 : Numerics.SpanFeatureBounds (atomOwner ⟨6877,by decide⟩) (atomSpan ⟨6877,by decide⟩) (atomLeft ⟨6877,by decide⟩) (atomRight ⟨6877,by decide⟩) := by
  have hs : atomSpan ⟨6877,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6877,by decide⟩ = (⟨3712670839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6877,by decide⟩ = (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6877_0_0j0
  · exact n6877_0_0j1
  · exact n6877_0_0j2
  · exact n6877_0_0j3
  · exact n6877_0_0j4
  · exact n6877_0_0j5
  · exact n6877_0_0j6
  · exact n6877_0_0j7
  · exact n6877_0_0j8
  · exact n6877_0_0j9
  · exact n6877_0_0j10
private theorem n6878_0_0j0 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6878_0_0v (by simp) n6878_0_0t0
private theorem n6878_0_0j1 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6878_0_0v (by simp) n6878_0_0t1
private theorem n6878_0_0j2 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6878_0_0v (by simp) n6878_0_0t2
private theorem n6878_0_0j3 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6878_0_0v (by simp) n6878_0_0t3
private theorem n6878_0_0j5 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6878_0_0v (by simp) n6878_0_0t5
private theorem n6878_0_0j6 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6878_0_0v (fun _ => activeSpan131) n6878_0_0t6
private theorem n6878_0_0j7 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6878_0_0v (by simp) n6878_0_0t7
private theorem n6878_0_0j8 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6878_0_0v (by simp) n6878_0_0t8
private theorem n6878_0_0j9 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6878_0_0v (by simp) n6878_0_0t9
private theorem n6878_0_0j4 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6878_valid endpointValue6879_valid endpointPass6878_4
private theorem n6878_0_0j10 : SpanFeatureComponent (atomOwner ⟨6878,by decide⟩) 131 (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) (⟨17188657,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6878_valid endpointValue6879_valid endpointPass6878_10
theorem atomReplay6878 : Numerics.SpanFeatureBounds (atomOwner ⟨6878,by decide⟩) (atomSpan ⟨6878,by decide⟩) (atomLeft ⟨6878,by decide⟩) (atomRight ⟨6878,by decide⟩) := by
  have hs : atomSpan ⟨6878,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6878,by decide⟩ = (⟨29701682389,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6878,by decide⟩ = (⟨17188657,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6878_0_0j0
  · exact n6878_0_0j1
  · exact n6878_0_0j2
  · exact n6878_0_0j3
  · exact n6878_0_0j4
  · exact n6878_0_0j5
  · exact n6878_0_0j6
  · exact n6878_0_0j7
  · exact n6878_0_0j8
  · exact n6878_0_0j9
  · exact n6878_0_0j10
private theorem n6879_0_0j0 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6879_0_0v (by simp) n6879_0_0t0
private theorem n6879_0_0j1 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6879_0_0v (by simp) n6879_0_0t1
private theorem n6879_0_0j2 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6879_0_0v (by simp) n6879_0_0t2
private theorem n6879_0_0j3 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6879_0_0v (by simp) n6879_0_0t3
private theorem n6879_0_0j5 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6879_0_0v (by simp) n6879_0_0t5
private theorem n6879_0_0j6 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6879_0_0v (fun _ => activeSpan131) n6879_0_0t6
private theorem n6879_0_0j7 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6879_0_0v (by simp) n6879_0_0t7
private theorem n6879_0_0j8 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6879_0_0v (by simp) n6879_0_0t8
private theorem n6879_0_0j9 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6879_0_0v (by simp) n6879_0_0t9
private theorem n6879_0_0j4 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6879_valid endpointValue6880_valid endpointPass6879_4
private theorem n6879_0_0j10 : SpanFeatureComponent (atomOwner ⟨6879,by decide⟩) 131 (⟨17188657,26214400,by decide,by decide⟩ : ℚ) (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6879_valid endpointValue6880_valid endpointPass6879_10
theorem atomReplay6879 : Numerics.SpanFeatureBounds (atomOwner ⟨6879,by decide⟩) (atomSpan ⟨6879,by decide⟩) (atomLeft ⟨6879,by decide⟩) (atomRight ⟨6879,by decide⟩) := by
  have hs : atomSpan ⟨6879,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6879,by decide⟩ = (⟨17188657,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6879,by decide⟩ = (⟨29702317427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6879_0_0j0
  · exact n6879_0_0j1
  · exact n6879_0_0j2
  · exact n6879_0_0j3
  · exact n6879_0_0j4
  · exact n6879_0_0j5
  · exact n6879_0_0j6
  · exact n6879_0_0j7
  · exact n6879_0_0j8
  · exact n6879_0_0j9
  · exact n6879_0_0j10

theorem replayPart214 : CoversIndices AtomReplayed 6848 6880 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6848 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6848
  · intro h
    exact atomReplay6849
  · intro h
    exact atomReplay6850
  · intro h
    exact atomReplay6851
  · intro h
    exact atomReplay6852
  · intro h
    exact atomReplay6853
  · intro h
    exact atomReplay6854
  · intro h
    exact atomReplay6855
  · intro h
    exact atomReplay6856
  · intro h
    exact atomReplay6857
  · intro h
    exact atomReplay6858
  · intro h
    exact atomReplay6859
  · intro h
    exact atomReplay6860
  · intro h
    exact atomReplay6861
  · intro h
    exact atomReplay6862
  · intro h
    exact atomReplay6863
  · intro h
    exact atomReplay6864
  · intro h
    exact atomReplay6865
  · intro h
    exact atomReplay6866
  · intro h
    exact atomReplay6867
  · intro h
    exact atomReplay6868
  · intro h
    exact atomReplay6869
  · intro h
    exact atomReplay6870
  · intro h
    exact atomReplay6871
  · intro h
    exact atomReplay6872
  · intro h
    exact atomReplay6873
  · intro h
    exact atomReplay6874
  · intro h
    exact atomReplay6875
  · intro h
    exact atomReplay6876
  · intro h
    exact atomReplay6877
  · intro h
    exact atomReplay6878
  · intro h
    exact atomReplay6879
end Frankl.CertificateFeature
