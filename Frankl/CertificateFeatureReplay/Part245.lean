import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part245
import Frankl.CertificateFeatureReplay.Part243
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7840_0_0j0 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7840_0_0v (by simp) n7840_0_0t0
private theorem n7840_0_0j1 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7840_0_0v (by simp) n7840_0_0t1
private theorem n7840_0_0j2 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7840_0_0v (by simp) n7840_0_0t2
private theorem n7840_0_0j3 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7840_0_0v (by simp) n7840_0_0t3
private theorem n7840_0_0j5 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7840_0_0v (by simp) n7840_0_0t5
private theorem n7840_0_0j6 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7840_0_0v (fun _ => activeSpan132) n7840_0_0t6
private theorem n7840_0_0j7 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7840_0_0v (by simp) n7840_0_0t7
private theorem n7840_0_0j8 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7840_0_0v (by simp) n7840_0_0t8
private theorem n7840_0_0j9 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7840_0_0v (by simp) n7840_0_0t9
private theorem n7840_0_0j4 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7840_valid endpointValue7841_valid endpointPass7840_4
private theorem n7840_0_0j10 : SpanFeatureComponent (atomOwner ⟨7840,by decide⟩) 132 (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7840_valid endpointValue7841_valid endpointPass7840_10
theorem atomReplay7840 : Numerics.SpanFeatureBounds (atomOwner ⟨7840,by decide⟩) (atomSpan ⟨7840,by decide⟩) (atomLeft ⟨7840,by decide⟩) (atomRight ⟨7840,by decide⟩) := by
  have hs : atomSpan ⟨7840,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7840,by decide⟩ = (⟨6014267971,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7840,by decide⟩ = (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7840_0_0j0
  · exact n7840_0_0j1
  · exact n7840_0_0j2
  · exact n7840_0_0j3
  · exact n7840_0_0j4
  · exact n7840_0_0j5
  · exact n7840_0_0j6
  · exact n7840_0_0j7
  · exact n7840_0_0j8
  · exact n7840_0_0j9
  · exact n7840_0_0j10
private theorem n7841_0_0j0 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7841_0_0v (by simp) n7841_0_0t0
private theorem n7841_0_0j1 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7841_0_0v (by simp) n7841_0_0t1
private theorem n7841_0_0j2 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7841_0_0v (by simp) n7841_0_0t2
private theorem n7841_0_0j3 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7841_0_0v (by simp) n7841_0_0t3
private theorem n7841_0_0j5 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7841_0_0v (by simp) n7841_0_0t5
private theorem n7841_0_0j6 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7841_0_0v (fun _ => activeSpan132) n7841_0_0t6
private theorem n7841_0_0j7 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7841_0_0v (by simp) n7841_0_0t7
private theorem n7841_0_0j8 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7841_0_0v (by simp) n7841_0_0t8
private theorem n7841_0_0j9 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7841_0_0v (by simp) n7841_0_0t9
private theorem n7841_0_0j4 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7841_valid endpointValue7842_valid endpointPass7841_4
private theorem n7841_0_0j10 : SpanFeatureComponent (atomOwner ⟨7841,by decide⟩) 132 (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7841_valid endpointValue7842_valid endpointPass7841_10
theorem atomReplay7841 : Numerics.SpanFeatureBounds (atomOwner ⟨7841,by decide⟩) (atomSpan ⟨7841,by decide⟩) (atomLeft ⟨7841,by decide⟩) (atomRight ⟨7841,by decide⟩) := by
  have hs : atomSpan ⟨7841,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7841,by decide⟩ = (⟨3758964839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7841,by decide⟩ = (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7841_0_0j0
  · exact n7841_0_0j1
  · exact n7841_0_0j2
  · exact n7841_0_0j3
  · exact n7841_0_0j4
  · exact n7841_0_0j5
  · exact n7841_0_0j6
  · exact n7841_0_0j7
  · exact n7841_0_0j8
  · exact n7841_0_0j9
  · exact n7841_0_0j10
private theorem n7842_0_0j0 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7842_0_0v (by simp) n7842_0_0t0
private theorem n7842_0_0j1 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7842_0_0v (by simp) n7842_0_0t1
private theorem n7842_0_0j2 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7842_0_0v (by simp) n7842_0_0t2
private theorem n7842_0_0j3 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7842_0_0v (by simp) n7842_0_0t3
private theorem n7842_0_0j5 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7842_0_0v (by simp) n7842_0_0t5
private theorem n7842_0_0j6 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7842_0_0v (fun _ => activeSpan132) n7842_0_0t6
private theorem n7842_0_0j7 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7842_0_0v (by simp) n7842_0_0t7
private theorem n7842_0_0j8 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7842_0_0v (by simp) n7842_0_0t8
private theorem n7842_0_0j9 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7842_0_0v (by simp) n7842_0_0t9
private theorem n7842_0_0j4 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7842_valid endpointValue7843_valid endpointPass7842_4
private theorem n7842_0_0j10 : SpanFeatureComponent (atomOwner ⟨7842,by decide⟩) 132 (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) (⟨469882403,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7842_valid endpointValue7843_valid endpointPass7842_10
theorem atomReplay7842 : Numerics.SpanFeatureBounds (atomOwner ⟨7842,by decide⟩) (atomSpan ⟨7842,by decide⟩) (atomLeft ⟨7842,by decide⟩) (atomRight ⟨7842,by decide⟩) := by
  have hs : atomSpan ⟨7842,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7842,by decide⟩ = (⟨1113781359,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7842,by decide⟩ = (⟨469882403,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7842_0_0j0
  · exact n7842_0_0j1
  · exact n7842_0_0j2
  · exact n7842_0_0j3
  · exact n7842_0_0j4
  · exact n7842_0_0j5
  · exact n7842_0_0j6
  · exact n7842_0_0j7
  · exact n7842_0_0j8
  · exact n7842_0_0j9
  · exact n7842_0_0j10
private theorem n7843_0_0j0 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7843_0_0v (by simp) n7843_0_0t0
private theorem n7843_0_0j1 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7843_0_0v (by simp) n7843_0_0t1
private theorem n7843_0_0j2 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7843_0_0v (by simp) n7843_0_0t2
private theorem n7843_0_0j3 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7843_0_0v (by simp) n7843_0_0t3
private theorem n7843_0_0j5 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7843_0_0v (by simp) n7843_0_0t5
private theorem n7843_0_0j6 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7843_0_0v (fun _ => activeSpan132) n7843_0_0t6
private theorem n7843_0_0j7 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7843_0_0v (by simp) n7843_0_0t7
private theorem n7843_0_0j8 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7843_0_0v (by simp) n7843_0_0t8
private theorem n7843_0_0j9 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7843_0_0v (by simp) n7843_0_0t9
private theorem n7843_0_0j4 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7843_valid endpointValue7844_valid endpointPass7843_4
private theorem n7843_0_0j10 : SpanFeatureComponent (atomOwner ⟨7843,by decide⟩) 132 (⟨469882403,707788800,by decide,by decide⟩ : ℚ) (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7843_valid endpointValue7844_valid endpointPass7843_10
theorem atomReplay7843 : Numerics.SpanFeatureBounds (atomOwner ⟨7843,by decide⟩) (atomSpan ⟨7843,by decide⟩) (atomLeft ⟨7843,by decide⟩) (atomRight ⟨7843,by decide⟩) := by
  have hs : atomSpan ⟨7843,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7843,by decide⟩ = (⟨469882403,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7843,by decide⟩ = (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7843_0_0j0
  · exact n7843_0_0j1
  · exact n7843_0_0j2
  · exact n7843_0_0j3
  · exact n7843_0_0j4
  · exact n7843_0_0j5
  · exact n7843_0_0j6
  · exact n7843_0_0j7
  · exact n7843_0_0j8
  · exact n7843_0_0j9
  · exact n7843_0_0j10
private theorem n7844_0_0j0 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7844_0_0v (by simp) n7844_0_0t0
private theorem n7844_0_0j1 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7844_0_0v (by simp) n7844_0_0t1
private theorem n7844_0_0j2 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7844_0_0v (by simp) n7844_0_0t2
private theorem n7844_0_0j3 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7844_0_0v (by simp) n7844_0_0t3
private theorem n7844_0_0j5 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7844_0_0v (by simp) n7844_0_0t5
private theorem n7844_0_0j6 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7844_0_0v (fun _ => activeSpan132) n7844_0_0t6
private theorem n7844_0_0j7 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7844_0_0v (by simp) n7844_0_0t7
private theorem n7844_0_0j8 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7844_0_0v (by simp) n7844_0_0t8
private theorem n7844_0_0j9 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7844_0_0v (by simp) n7844_0_0t9
private theorem n7844_0_0j4 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7844_valid endpointValue7845_valid endpointPass7844_4
private theorem n7844_0_0j10 : SpanFeatureComponent (atomOwner ⟨7844,by decide⟩) 132 (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) (⟨27845579,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7844_valid endpointValue7845_valid endpointPass7844_10
theorem atomReplay7844 : Numerics.SpanFeatureBounds (atomOwner ⟨7844,by decide⟩) (atomSpan ⟨7844,by decide⟩) (atomLeft ⟨7844,by decide⟩) (atomRight ⟨7844,by decide⟩) := by
  have hs : atomSpan ⟨7844,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7844,by decide⟩ = (⟨30072850003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7844,by decide⟩ = (⟨27845579,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7844_0_0j0
  · exact n7844_0_0j1
  · exact n7844_0_0j2
  · exact n7844_0_0j3
  · exact n7844_0_0j4
  · exact n7844_0_0j5
  · exact n7844_0_0j6
  · exact n7844_0_0j7
  · exact n7844_0_0j8
  · exact n7844_0_0j9
  · exact n7844_0_0j10
private theorem n7845_0_0j0 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7845_0_0v (by simp) n7845_0_0t0
private theorem n7845_0_0j1 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7845_0_0v (by simp) n7845_0_0t1
private theorem n7845_0_0j2 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7845_0_0v (by simp) n7845_0_0t2
private theorem n7845_0_0j3 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7845_0_0v (by simp) n7845_0_0t3
private theorem n7845_0_0j5 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7845_0_0v (by simp) n7845_0_0t5
private theorem n7845_0_0j6 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7845_0_0v (fun _ => activeSpan132) n7845_0_0t6
private theorem n7845_0_0j7 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7845_0_0v (by simp) n7845_0_0t7
private theorem n7845_0_0j8 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7845_0_0v (by simp) n7845_0_0t8
private theorem n7845_0_0j9 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7845_0_0v (by simp) n7845_0_0t9
private theorem n7845_0_0j4 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7845_valid endpointValue7846_valid endpointPass7845_4
private theorem n7845_0_0j10 : SpanFeatureComponent (atomOwner ⟨7845,by decide⟩) 132 (⟨27845579,41943040,by decide,by decide⟩ : ℚ) (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7845_valid endpointValue7846_valid endpointPass7845_10
theorem atomReplay7845 : Numerics.SpanFeatureBounds (atomOwner ⟨7845,by decide⟩) (atomSpan ⟨7845,by decide⟩) (atomLeft ⟨7845,by decide⟩) (atomRight ⟨7845,by decide⟩) := by
  have hs : atomSpan ⟨7845,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7845,by decide⟩ = (⟨27845579,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7845,by decide⟩ = (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7845_0_0j0
  · exact n7845_0_0j1
  · exact n7845_0_0j2
  · exact n7845_0_0j3
  · exact n7845_0_0j4
  · exact n7845_0_0j5
  · exact n7845_0_0j6
  · exact n7845_0_0j7
  · exact n7845_0_0j8
  · exact n7845_0_0j9
  · exact n7845_0_0j10
private theorem n7846_0_0j0 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7846_0_0v (by simp) n7846_0_0t0
private theorem n7846_0_0j1 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7846_0_0v (by simp) n7846_0_0t1
private theorem n7846_0_0j2 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7846_0_0v (by simp) n7846_0_0t2
private theorem n7846_0_0j3 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7846_0_0v (by simp) n7846_0_0t3
private theorem n7846_0_0j5 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7846_0_0v (by simp) n7846_0_0t5
private theorem n7846_0_0j6 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7846_0_0v (fun _ => activeSpan132) n7846_0_0t6
private theorem n7846_0_0j7 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7846_0_0v (by simp) n7846_0_0t7
private theorem n7846_0_0j8 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7846_0_0v (by simp) n7846_0_0t8
private theorem n7846_0_0j9 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7846_0_0v (by simp) n7846_0_0t9
private theorem n7846_0_0j4 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7846_valid endpointValue7847_valid endpointPass7846_4
private theorem n7846_0_0j10 : SpanFeatureComponent (atomOwner ⟨7846,by decide⟩) 132 (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) (⟨58738229,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7846_valid endpointValue7847_valid endpointPass7846_10
theorem atomReplay7846 : Numerics.SpanFeatureBounds (atomOwner ⟨7846,by decide⟩) (atomSpan ⟨7846,by decide⟩) (atomLeft ⟨7846,by decide⟩) (atomRight ⟨7846,by decide⟩) := by
  have hs : atomSpan ⟨7846,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7846,by decide⟩ = (⟨30073599737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7846,by decide⟩ = (⟨58738229,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7846_0_0j0
  · exact n7846_0_0j1
  · exact n7846_0_0j2
  · exact n7846_0_0j3
  · exact n7846_0_0j4
  · exact n7846_0_0j5
  · exact n7846_0_0j6
  · exact n7846_0_0j7
  · exact n7846_0_0j8
  · exact n7846_0_0j9
  · exact n7846_0_0j10
private theorem n7847_0_0j0 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7847_0_0v (by simp) n7847_0_0t0
private theorem n7847_0_0j1 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7847_0_0v (by simp) n7847_0_0t1
private theorem n7847_0_0j2 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7847_0_0v (by simp) n7847_0_0t2
private theorem n7847_0_0j3 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7847_0_0v (by simp) n7847_0_0t3
private theorem n7847_0_0j5 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7847_0_0v (by simp) n7847_0_0t5
private theorem n7847_0_0j6 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7847_0_0v (fun _ => activeSpan132) n7847_0_0t6
private theorem n7847_0_0j7 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7847_0_0v (by simp) n7847_0_0t7
private theorem n7847_0_0j8 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7847_0_0v (by simp) n7847_0_0t8
private theorem n7847_0_0j9 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7847_0_0v (by simp) n7847_0_0t9
private theorem n7847_0_0j4 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7847_valid endpointValue7848_valid endpointPass7847_4
private theorem n7847_0_0j10 : SpanFeatureComponent (atomOwner ⟨7847,by decide⟩) 132 (⟨58738229,88473600,by decide,by decide⟩ : ℚ) (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7847_valid endpointValue7848_valid endpointPass7847_10
theorem atomReplay7847 : Numerics.SpanFeatureBounds (atomOwner ⟨7847,by decide⟩) (atomSpan ⟨7847,by decide⟩) (atomLeft ⟨7847,by decide⟩) (atomRight ⟨7847,by decide⟩) := by
  have hs : atomSpan ⟨7847,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7847,by decide⟩ = (⟨58738229,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7847,by decide⟩ = (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7847_0_0j0
  · exact n7847_0_0j1
  · exact n7847_0_0j2
  · exact n7847_0_0j3
  · exact n7847_0_0j4
  · exact n7847_0_0j5
  · exact n7847_0_0j6
  · exact n7847_0_0j7
  · exact n7847_0_0j8
  · exact n7847_0_0j9
  · exact n7847_0_0j10
private theorem n7848_0_0j0 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7848_0_0v (by simp) n7848_0_0t0
private theorem n7848_0_0j1 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7848_0_0v (by simp) n7848_0_0t1
private theorem n7848_0_0j2 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7848_0_0v (by simp) n7848_0_0t2
private theorem n7848_0_0j3 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7848_0_0v (by simp) n7848_0_0t3
private theorem n7848_0_0j5 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7848_0_0v (by simp) n7848_0_0t5
private theorem n7848_0_0j6 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7848_0_0v (fun _ => activeSpan132) n7848_0_0t6
private theorem n7848_0_0j7 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7848_0_0v (by simp) n7848_0_0t7
private theorem n7848_0_0j8 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7848_0_0v (by simp) n7848_0_0t8
private theorem n7848_0_0j9 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7848_0_0v (by simp) n7848_0_0t9
private theorem n7848_0_0j4 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7848_valid endpointValue7849_valid endpointPass7848_4
private theorem n7848_0_0j10 : SpanFeatureComponent (atomOwner ⟨7848,by decide⟩) 132 (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7848_valid endpointValue7849_valid endpointPass7848_10
theorem atomReplay7848 : Numerics.SpanFeatureBounds (atomOwner ⟨7848,by decide⟩) (atomSpan ⟨7848,by decide⟩) (atomLeft ⟨7848,by decide⟩) (atomRight ⟨7848,by decide⟩) := by
  have hs : atomSpan ⟨7848,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7848,by decide⟩ = (⟨1113864661,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7848,by decide⟩ = (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7848_0_0j0
  · exact n7848_0_0j1
  · exact n7848_0_0j2
  · exact n7848_0_0j3
  · exact n7848_0_0j4
  · exact n7848_0_0j5
  · exact n7848_0_0j6
  · exact n7848_0_0j7
  · exact n7848_0_0j8
  · exact n7848_0_0j9
  · exact n7848_0_0j10
private theorem n7849_0_0j0 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7849_0_0v (by simp) n7849_0_0t0
private theorem n7849_0_0j1 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7849_0_0v (by simp) n7849_0_0t1
private theorem n7849_0_0j2 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7849_0_0v (by simp) n7849_0_0t2
private theorem n7849_0_0j3 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7849_0_0v (by simp) n7849_0_0t3
private theorem n7849_0_0j5 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7849_0_0v (by simp) n7849_0_0t5
private theorem n7849_0_0j6 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7849_0_0v (fun _ => activeSpan132) n7849_0_0t6
private theorem n7849_0_0j7 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7849_0_0v (by simp) n7849_0_0t7
private theorem n7849_0_0j8 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7849_0_0v (by simp) n7849_0_0t8
private theorem n7849_0_0j9 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7849_0_0v (by simp) n7849_0_0t9
private theorem n7849_0_0j4 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7849_valid endpointValue7850_valid endpointPass7849_4
private theorem n7849_0_0j10 : SpanFeatureComponent (atomOwner ⟨7849,by decide⟩) 132 (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7849_valid endpointValue7850_valid endpointPass7849_10
theorem atomReplay7849 : Numerics.SpanFeatureBounds (atomOwner ⟨7849,by decide⟩) (atomSpan ⟨7849,by decide⟩) (atomLeft ⟨7849,by decide⟩) (atomRight ⟨7849,by decide⟩) := by
  have hs : atomSpan ⟨7849,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7849,by decide⟩ = (⟨3759339691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7849,by decide⟩ = (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7849_0_0j0
  · exact n7849_0_0j1
  · exact n7849_0_0j2
  · exact n7849_0_0j3
  · exact n7849_0_0j4
  · exact n7849_0_0j5
  · exact n7849_0_0j6
  · exact n7849_0_0j7
  · exact n7849_0_0j8
  · exact n7849_0_0j9
  · exact n7849_0_0j10
private theorem n7850_0_0j0 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7850_0_0v (by simp) n7850_0_0t0
private theorem n7850_0_0j1 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7850_0_0v (by simp) n7850_0_0t1
private theorem n7850_0_0j2 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7850_0_0v (by simp) n7850_0_0t2
private theorem n7850_0_0j3 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7850_0_0v (by simp) n7850_0_0t3
private theorem n7850_0_0j5 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7850_0_0v (by simp) n7850_0_0t5
private theorem n7850_0_0j6 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7850_0_0v (fun _ => activeSpan132) n7850_0_0t6
private theorem n7850_0_0j7 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7850_0_0v (by simp) n7850_0_0t7
private theorem n7850_0_0j8 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7850_0_0v (by simp) n7850_0_0t8
private theorem n7850_0_0j9 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7850_0_0v (by simp) n7850_0_0t9
private theorem n7850_0_0j4 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7850_valid endpointValue7851_valid endpointPass7850_4
private theorem n7850_0_0j10 : SpanFeatureComponent (atomOwner ⟨7850,by decide⟩) 132 (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) (⟨17404779,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7850_valid endpointValue7851_valid endpointPass7850_10
theorem atomReplay7850 : Numerics.SpanFeatureBounds (atomOwner ⟨7850,by decide⟩) (atomSpan ⟨7850,by decide⟩) (atomLeft ⟨7850,by decide⟩) (atomRight ⟨7850,by decide⟩) := by
  have hs : atomSpan ⟨7850,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7850,by decide⟩ = (⟨6015017657,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7850,by decide⟩ = (⟨17404779,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7850_0_0j0
  · exact n7850_0_0j1
  · exact n7850_0_0j2
  · exact n7850_0_0j3
  · exact n7850_0_0j4
  · exact n7850_0_0j5
  · exact n7850_0_0j6
  · exact n7850_0_0j7
  · exact n7850_0_0j8
  · exact n7850_0_0j9
  · exact n7850_0_0j10
private theorem n7851_0_0j0 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7851_0_0v (by simp) n7851_0_0t0
private theorem n7851_0_0j1 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7851_0_0v (by simp) n7851_0_0t1
private theorem n7851_0_0j2 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7851_0_0v (by simp) n7851_0_0t2
private theorem n7851_0_0j3 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7851_0_0v (by simp) n7851_0_0t3
private theorem n7851_0_0j5 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7851_0_0v (by simp) n7851_0_0t5
private theorem n7851_0_0j6 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7851_0_0v (fun _ => activeSpan132) n7851_0_0t6
private theorem n7851_0_0j7 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7851_0_0v (by simp) n7851_0_0t7
private theorem n7851_0_0j8 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7851_0_0v (by simp) n7851_0_0t8
private theorem n7851_0_0j9 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7851_0_0v (by simp) n7851_0_0t9
private theorem n7851_0_0j4 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7851_valid endpointValue7852_valid endpointPass7851_4
private theorem n7851_0_0j10 : SpanFeatureComponent (atomOwner ⟨7851,by decide⟩) 132 (⟨17404779,26214400,by decide,by decide⟩ : ℚ) (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7851_valid endpointValue7852_valid endpointPass7851_10
theorem atomReplay7851 : Numerics.SpanFeatureBounds (atomOwner ⟨7851,by decide⟩) (atomSpan ⟨7851,by decide⟩) (atomLeft ⟨7851,by decide⟩) (atomRight ⟨7851,by decide⟩) := by
  have hs : atomSpan ⟨7851,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7851,by decide⟩ = (⟨17404779,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7851,by decide⟩ = (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7851_0_0j0
  · exact n7851_0_0j1
  · exact n7851_0_0j2
  · exact n7851_0_0j3
  · exact n7851_0_0j4
  · exact n7851_0_0j5
  · exact n7851_0_0j6
  · exact n7851_0_0j7
  · exact n7851_0_0j8
  · exact n7851_0_0j9
  · exact n7851_0_0j10
private theorem n7852_0_0j0 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7852_0_0v (by simp) n7852_0_0t0
private theorem n7852_0_0j1 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7852_0_0v (by simp) n7852_0_0t1
private theorem n7852_0_0j2 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7852_0_0v (by simp) n7852_0_0t2
private theorem n7852_0_0j3 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7852_0_0v (by simp) n7852_0_0t3
private theorem n7852_0_0j5 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7852_0_0v (by simp) n7852_0_0t5
private theorem n7852_0_0j6 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7852_0_0v (fun _ => activeSpan132) n7852_0_0t6
private theorem n7852_0_0j7 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7852_0_0v (by simp) n7852_0_0t7
private theorem n7852_0_0j8 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7852_0_0v (by simp) n7852_0_0t8
private theorem n7852_0_0j9 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7852_0_0v (by simp) n7852_0_0t9
private theorem n7852_0_0j4 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7852_valid endpointValue7853_valid endpointPass7852_4
private theorem n7852_0_0j10 : SpanFeatureComponent (atomOwner ⟨7852,by decide⟩) 132 (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7852_valid endpointValue7853_valid endpointPass7852_10
theorem atomReplay7852 : Numerics.SpanFeatureBounds (atomOwner ⟨7852,by decide⟩) (atomSpan ⟨7852,by decide⟩) (atomLeft ⟨7852,by decide⟩) (atomRight ⟨7852,by decide⟩) := by
  have hs : atomSpan ⟨7852,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7852,by decide⟩ = (⟨30075827003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7852,by decide⟩ = (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7852_0_0j0
  · exact n7852_0_0j1
  · exact n7852_0_0j2
  · exact n7852_0_0j3
  · exact n7852_0_0j4
  · exact n7852_0_0j5
  · exact n7852_0_0j6
  · exact n7852_0_0j7
  · exact n7852_0_0j8
  · exact n7852_0_0j9
  · exact n7852_0_0j10
private theorem n7853_0_0j0 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7853_0_0v (by simp) n7853_0_0t0
private theorem n7853_0_0j1 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7853_0_0v (by simp) n7853_0_0t1
private theorem n7853_0_0j2 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7853_0_0v (by simp) n7853_0_0t2
private theorem n7853_0_0j3 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7853_0_0v (by simp) n7853_0_0t3
private theorem n7853_0_0j5 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7853_0_0v (by simp) n7853_0_0t5
private theorem n7853_0_0j6 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7853_0_0v (fun _ => activeSpan132) n7853_0_0t6
private theorem n7853_0_0j7 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7853_0_0v (by simp) n7853_0_0t7
private theorem n7853_0_0j8 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7853_0_0v (by simp) n7853_0_0t8
private theorem n7853_0_0j9 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7853_0_0v (by simp) n7853_0_0t9
private theorem n7853_0_0j4 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7853_valid endpointValue7854_valid endpointPass7853_4
private theorem n7853_0_0j10 : SpanFeatureComponent (atomOwner ⟨7853,by decide⟩) 132 (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7853_valid endpointValue7854_valid endpointPass7853_10
theorem atomReplay7853 : Numerics.SpanFeatureBounds (atomOwner ⟨7853,by decide⟩) (atomSpan ⟨7853,by decide⟩) (atomLeft ⟨7853,by decide⟩) (atomRight ⟨7853,by decide⟩) := by
  have hs : atomSpan ⟨7853,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7853,by decide⟩ = (⟨3759524369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7853,by decide⟩ = (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7853_0_0j0
  · exact n7853_0_0j1
  · exact n7853_0_0j2
  · exact n7853_0_0j3
  · exact n7853_0_0j4
  · exact n7853_0_0j5
  · exact n7853_0_0j6
  · exact n7853_0_0j7
  · exact n7853_0_0j8
  · exact n7853_0_0j9
  · exact n7853_0_0j10
private theorem n7854_0_0j0 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7854_0_0v (by simp) n7854_0_0t0
private theorem n7854_0_0j1 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7854_0_0v (by simp) n7854_0_0t1
private theorem n7854_0_0j2 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7854_0_0v (by simp) n7854_0_0t2
private theorem n7854_0_0j3 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7854_0_0v (by simp) n7854_0_0t3
private theorem n7854_0_0j5 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7854_0_0v (by simp) n7854_0_0t5
private theorem n7854_0_0j6 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7854_0_0v (fun _ => activeSpan132) n7854_0_0t6
private theorem n7854_0_0j7 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7854_0_0v (by simp) n7854_0_0t7
private theorem n7854_0_0j8 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7854_0_0v (by simp) n7854_0_0t8
private theorem n7854_0_0j9 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7854_0_0v (by simp) n7854_0_0t9
private theorem n7854_0_0j4 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7854_valid endpointValue7855_valid endpointPass7854_4
private theorem n7854_0_0j10 : SpanFeatureComponent (atomOwner ⟨7854,by decide⟩) 132 (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) (⟨36715,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7854_valid endpointValue7855_valid endpointPass7854_10
theorem atomReplay7854 : Numerics.SpanFeatureBounds (atomOwner ⟨7854,by decide⟩) (atomSpan ⟨7854,by decide⟩) (atomLeft ⟨7854,by decide⟩) (atomRight ⟨7854,by decide⟩) := by
  have hs : atomSpan ⟨7854,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7854,by decide⟩ = (⟨1113946739,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7854,by decide⟩ = (⟨36715,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7854_0_0j0
  · exact n7854_0_0j1
  · exact n7854_0_0j2
  · exact n7854_0_0j3
  · exact n7854_0_0j4
  · exact n7854_0_0j5
  · exact n7854_0_0j6
  · exact n7854_0_0j7
  · exact n7854_0_0j8
  · exact n7854_0_0j9
  · exact n7854_0_0j10
private theorem n7855_0_0j0 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7855_0_0v (by simp) n7855_0_0t0
private theorem n7855_0_0j1 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7855_0_0v (by simp) n7855_0_0t1
private theorem n7855_0_0j2 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7855_0_0v (by simp) n7855_0_0t2
private theorem n7855_0_0j3 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7855_0_0v (by simp) n7855_0_0t3
private theorem n7855_0_0j5 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7855_0_0v (by simp) n7855_0_0t5
private theorem n7855_0_0j6 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7855_0_0v (fun _ => activeSpan132) n7855_0_0t6
private theorem n7855_0_0j7 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7855_0_0v (by simp) n7855_0_0t7
private theorem n7855_0_0j8 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7855_0_0v (by simp) n7855_0_0t8
private theorem n7855_0_0j9 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7855_0_0v (by simp) n7855_0_0t9
private theorem n7855_0_0j4 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7855_valid endpointValue7856_valid endpointPass7855_4
private theorem n7855_0_0j10 : SpanFeatureComponent (atomOwner ⟨7855,by decide⟩) 132 (⟨36715,55296,by decide,by decide⟩ : ℚ) (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7855_valid endpointValue7856_valid endpointPass7855_10
theorem atomReplay7855 : Numerics.SpanFeatureBounds (atomOwner ⟨7855,by decide⟩) (atomSpan ⟨7855,by decide⟩) (atomLeft ⟨7855,by decide⟩) (atomRight ⟨7855,by decide⟩) := by
  have hs : atomSpan ⟨7855,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7855,by decide⟩ = (⟨36715,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7855,by decide⟩ = (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7855_0_0j0
  · exact n7855_0_0j1
  · exact n7855_0_0j2
  · exact n7855_0_0j3
  · exact n7855_0_0j4
  · exact n7855_0_0j5
  · exact n7855_0_0j6
  · exact n7855_0_0j7
  · exact n7855_0_0j8
  · exact n7855_0_0j9
  · exact n7855_0_0j10
private theorem n7856_0_0j0 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7856_0_0v (by simp) n7856_0_0t0
private theorem n7856_0_0j1 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7856_0_0v (by simp) n7856_0_0t1
private theorem n7856_0_0j2 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7856_0_0v (by simp) n7856_0_0t2
private theorem n7856_0_0j3 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7856_0_0v (by simp) n7856_0_0t3
private theorem n7856_0_0j5 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7856_0_0v (by simp) n7856_0_0t5
private theorem n7856_0_0j6 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7856_0_0v (fun _ => activeSpan132) n7856_0_0t6
private theorem n7856_0_0j7 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7856_0_0v (by simp) n7856_0_0t7
private theorem n7856_0_0j8 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7856_0_0v (by simp) n7856_0_0t8
private theorem n7856_0_0j9 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7856_0_0v (by simp) n7856_0_0t9
private theorem n7856_0_0j4 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7856_valid endpointValue7857_valid endpointPass7856_4
private theorem n7856_0_0j10 : SpanFeatureComponent (atomOwner ⟨7856,by decide⟩) 132 (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) (⟨139248413,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7856_valid endpointValue7857_valid endpointPass7856_10
theorem atomReplay7856 : Numerics.SpanFeatureBounds (atomOwner ⟨7856,by decide⟩) (atomSpan ⟨7856,by decide⟩) (atomLeft ⟨7856,by decide⟩) (atomRight ⟨7856,by decide⟩) := by
  have hs : atomSpan ⟨7856,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7856,by decide⟩ = (⟨30077293087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7856,by decide⟩ = (⟨139248413,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7856_0_0j0
  · exact n7856_0_0j1
  · exact n7856_0_0j2
  · exact n7856_0_0j3
  · exact n7856_0_0j4
  · exact n7856_0_0j5
  · exact n7856_0_0j6
  · exact n7856_0_0j7
  · exact n7856_0_0j8
  · exact n7856_0_0j9
  · exact n7856_0_0j10
private theorem n7857_0_0j0 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7857_0_0v (by simp) n7857_0_0t0
private theorem n7857_0_0j1 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7857_0_0v (by simp) n7857_0_0t1
private theorem n7857_0_0j2 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7857_0_0v (by simp) n7857_0_0t2
private theorem n7857_0_0j3 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7857_0_0v (by simp) n7857_0_0t3
private theorem n7857_0_0j5 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7857_0_0v (by simp) n7857_0_0t5
private theorem n7857_0_0j6 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7857_0_0v (fun _ => activeSpan132) n7857_0_0t6
private theorem n7857_0_0j7 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7857_0_0v (by simp) n7857_0_0t7
private theorem n7857_0_0j8 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7857_0_0v (by simp) n7857_0_0t8
private theorem n7857_0_0j9 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7857_0_0v (by simp) n7857_0_0t9
private theorem n7857_0_0j4 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7857_valid endpointValue7858_valid endpointPass7857_4
private theorem n7857_0_0j10 : SpanFeatureComponent (atomOwner ⟨7857,by decide⟩) 132 (⟨139248413,209715200,by decide,by decide⟩ : ℚ) (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7857_valid endpointValue7858_valid endpointPass7857_10
theorem atomReplay7857 : Numerics.SpanFeatureBounds (atomOwner ⟨7857,by decide⟩) (atomSpan ⟨7857,by decide⟩) (atomLeft ⟨7857,by decide⟩) (atomRight ⟨7857,by decide⟩) := by
  have hs : atomSpan ⟨7857,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7857,by decide⟩ = (⟨139248413,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7857,by decide⟩ = (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7857_0_0j0
  · exact n7857_0_0j1
  · exact n7857_0_0j2
  · exact n7857_0_0j3
  · exact n7857_0_0j4
  · exact n7857_0_0j5
  · exact n7857_0_0j6
  · exact n7857_0_0j7
  · exact n7857_0_0j8
  · exact n7857_0_0j9
  · exact n7857_0_0j10
private theorem n7858_0_0j0 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7858_0_0v (by simp) n7858_0_0t0
private theorem n7858_0_0j1 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7858_0_0v (by simp) n7858_0_0t1
private theorem n7858_0_0j2 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7858_0_0v (by simp) n7858_0_0t2
private theorem n7858_0_0j3 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7858_0_0v (by simp) n7858_0_0t3
private theorem n7858_0_0j5 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7858_0_0v (by simp) n7858_0_0t5
private theorem n7858_0_0j6 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7858_0_0v (fun _ => activeSpan132) n7858_0_0t6
private theorem n7858_0_0j7 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7858_0_0v (by simp) n7858_0_0t7
private theorem n7858_0_0j8 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7858_0_0v (by simp) n7858_0_0t8
private theorem n7858_0_0j9 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7858_0_0v (by simp) n7858_0_0t9
private theorem n7858_0_0j4 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7858_valid endpointValue7859_valid endpointPass7858_4
private theorem n7858_0_0j10 : SpanFeatureComponent (atomOwner ⟨7858,by decide⟩) 132 (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) (⟨469974727,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7858_valid endpointValue7859_valid endpointPass7858_10
theorem atomReplay7858 : Numerics.SpanFeatureBounds (atomOwner ⟨7858,by decide⟩) (atomSpan ⟨7858,by decide⟩) (atomLeft ⟨7858,by decide⟩) (atomRight ⟨7858,by decide⟩) := by
  have hs : atomSpan ⟨7858,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7858,by decide⟩ = (⟨30078020357,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7858,by decide⟩ = (⟨469974727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7858_0_0j0
  · exact n7858_0_0j1
  · exact n7858_0_0j2
  · exact n7858_0_0j3
  · exact n7858_0_0j4
  · exact n7858_0_0j5
  · exact n7858_0_0j6
  · exact n7858_0_0j7
  · exact n7858_0_0j8
  · exact n7858_0_0j9
  · exact n7858_0_0j10
private theorem n7859_0_0j0 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7859_0_0v (by simp) n7859_0_0t0
private theorem n7859_0_0j1 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7859_0_0v (by simp) n7859_0_0t1
private theorem n7859_0_0j2 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7859_0_0v (by simp) n7859_0_0t2
private theorem n7859_0_0j3 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7859_0_0v (by simp) n7859_0_0t3
private theorem n7859_0_0j5 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7859_0_0v (by simp) n7859_0_0t5
private theorem n7859_0_0j6 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7859_0_0v (fun _ => activeSpan132) n7859_0_0t6
private theorem n7859_0_0j7 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7859_0_0v (by simp) n7859_0_0t7
private theorem n7859_0_0j8 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7859_0_0v (by simp) n7859_0_0t8
private theorem n7859_0_0j9 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7859_0_0v (by simp) n7859_0_0t9
private theorem n7859_0_0j4 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7859_valid endpointValue7860_valid endpointPass7859_4
private theorem n7859_0_0j10 : SpanFeatureComponent (atomOwner ⟨7859,by decide⟩) 132 (⟨469974727,707788800,by decide,by decide⟩ : ℚ) (⟨222805509,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7859_valid endpointValue7860_valid endpointPass7859_10
theorem atomReplay7859 : Numerics.SpanFeatureBounds (atomOwner ⟨7859,by decide⟩) (atomSpan ⟨7859,by decide⟩) (atomLeft ⟨7859,by decide⟩) (atomRight ⟨7859,by decide⟩) := by
  have hs : atomSpan ⟨7859,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7859,by decide⟩ = (⟨469974727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7859,by decide⟩ = (⟨222805509,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7859_0_0j0
  · exact n7859_0_0j1
  · exact n7859_0_0j2
  · exact n7859_0_0j3
  · exact n7859_0_0j4
  · exact n7859_0_0j5
  · exact n7859_0_0j6
  · exact n7859_0_0j7
  · exact n7859_0_0j8
  · exact n7859_0_0j9
  · exact n7859_0_0j10
private theorem n7860_0_0j0 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7860_0_0v (by simp) n7860_0_0t0
private theorem n7860_0_0j1 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7860_0_0v (by simp) n7860_0_0t1
private theorem n7860_0_0j2 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7860_0_0v (by simp) n7860_0_0t2
private theorem n7860_0_0j3 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7860_0_0v (by simp) n7860_0_0t3
private theorem n7860_0_0j5 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7860_0_0v (by simp) n7860_0_0t5
private theorem n7860_0_0j6 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7860_0_0v (fun _ => activeSpan132) n7860_0_0t6
private theorem n7860_0_0j7 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7860_0_0v (by simp) n7860_0_0t7
private theorem n7860_0_0j8 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7860_0_0v (by simp) n7860_0_0t8
private theorem n7860_0_0j9 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7860_0_0v (by simp) n7860_0_0t9
private theorem n7860_0_0j4 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7860_valid endpointValue7861_valid endpointPass7860_4
private theorem n7860_0_0j10 : SpanFeatureComponent (atomOwner ⟨7860,by decide⟩) 132 (⟨222805509,335544320,by decide,by decide⟩ : ℚ) (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7860_valid endpointValue7861_valid endpointPass7860_10
theorem atomReplay7860 : Numerics.SpanFeatureBounds (atomOwner ⟨7860,by decide⟩) (atomSpan ⟨7860,by decide⟩) (atomLeft ⟨7860,by decide⟩) (atomRight ⟨7860,by decide⟩) := by
  have hs : atomSpan ⟨7860,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7860,by decide⟩ = (⟨222805509,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7860,by decide⟩ = (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7860_0_0j0
  · exact n7860_0_0j1
  · exact n7860_0_0j2
  · exact n7860_0_0j3
  · exact n7860_0_0j4
  · exact n7860_0_0j5
  · exact n7860_0_0j6
  · exact n7860_0_0j7
  · exact n7860_0_0j8
  · exact n7860_0_0j9
  · exact n7860_0_0j10
private theorem n7861_0_0j0 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7861_0_0v (by simp) n7861_0_0t0
private theorem n7861_0_0j1 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7861_0_0v (by simp) n7861_0_0t1
private theorem n7861_0_0j2 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7861_0_0v (by simp) n7861_0_0t2
private theorem n7861_0_0j3 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7861_0_0v (by simp) n7861_0_0t3
private theorem n7861_0_0j5 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7861_0_0v (by simp) n7861_0_0t5
private theorem n7861_0_0j6 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7861_0_0v (fun _ => activeSpan132) n7861_0_0t6
private theorem n7861_0_0j7 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7861_0_0v (by simp) n7861_0_0t7
private theorem n7861_0_0j8 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7861_0_0v (by simp) n7861_0_0t8
private theorem n7861_0_0j9 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7861_0_0v (by simp) n7861_0_0t9
private theorem n7861_0_0j4 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7861_valid endpointValue7862_valid endpointPass7861_4
private theorem n7861_0_0j10 : SpanFeatureComponent (atomOwner ⟨7861,by decide⟩) 132 (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7861_valid endpointValue7862_valid endpointPass7861_10
theorem atomReplay7861 : Numerics.SpanFeatureBounds (atomOwner ⟨7861,by decide⟩) (atomSpan ⟨7861,by decide⟩) (atomLeft ⟨7861,by decide⟩) (atomRight ⟨7861,by decide⟩) := by
  have hs : atomSpan ⟨7861,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7861,by decide⟩ = (⟨3759887989,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7861,by decide⟩ = (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7861_0_0j0
  · exact n7861_0_0j1
  · exact n7861_0_0j2
  · exact n7861_0_0j3
  · exact n7861_0_0j4
  · exact n7861_0_0j5
  · exact n7861_0_0j6
  · exact n7861_0_0j7
  · exact n7861_0_0j8
  · exact n7861_0_0j9
  · exact n7861_0_0j10
private theorem n7862_0_0j0 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7862_0_0v (by simp) n7862_0_0t0
private theorem n7862_0_0j1 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7862_0_0v (by simp) n7862_0_0t1
private theorem n7862_0_0j2 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7862_0_0v (by simp) n7862_0_0t2
private theorem n7862_0_0j3 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7862_0_0v (by simp) n7862_0_0t3
private theorem n7862_0_0j5 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7862_0_0v (by simp) n7862_0_0t5
private theorem n7862_0_0j6 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7862_0_0v (fun _ => activeSpan132) n7862_0_0t6
private theorem n7862_0_0j7 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7862_0_0v (by simp) n7862_0_0t7
private theorem n7862_0_0j8 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7862_0_0v (by simp) n7862_0_0t8
private theorem n7862_0_0j9 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7862_0_0v (by simp) n7862_0_0t9
private theorem n7862_0_0j4 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7862_valid endpointValue7863_valid endpointPass7862_4
private theorem n7862_0_0j10 : SpanFeatureComponent (atomOwner ⟨7862,by decide⟩) 132 (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) (⟨2175913,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7862_valid endpointValue7863_valid endpointPass7862_10
theorem atomReplay7862 : Numerics.SpanFeatureBounds (atomOwner ⟨7862,by decide⟩) (atomSpan ⟨7862,by decide⟩) (atomLeft ⟨7862,by decide⟩) (atomRight ⟨7862,by decide⟩) := by
  have hs : atomSpan ⟨7862,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7862,by decide⟩ = (⟨30079463113,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7862,by decide⟩ = (⟨2175913,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7862_0_0j0
  · exact n7862_0_0j1
  · exact n7862_0_0j2
  · exact n7862_0_0j3
  · exact n7862_0_0j4
  · exact n7862_0_0j5
  · exact n7862_0_0j6
  · exact n7862_0_0j7
  · exact n7862_0_0j8
  · exact n7862_0_0j9
  · exact n7862_0_0j10
private theorem n7863_0_0j0 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7863_0_0v (by simp) n7863_0_0t0
private theorem n7863_0_0j1 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7863_0_0v (by simp) n7863_0_0t1
private theorem n7863_0_0j2 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7863_0_0v (by simp) n7863_0_0t2
private theorem n7863_0_0j3 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7863_0_0v (by simp) n7863_0_0t3
private theorem n7863_0_0j5 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7863_0_0v (by simp) n7863_0_0t5
private theorem n7863_0_0j6 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7863_0_0v (fun _ => activeSpan132) n7863_0_0t6
private theorem n7863_0_0j7 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7863_0_0v (by simp) n7863_0_0t7
private theorem n7863_0_0j8 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7863_0_0v (by simp) n7863_0_0t8
private theorem n7863_0_0j9 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7863_0_0v (by simp) n7863_0_0t9
private theorem n7863_0_0j4 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7863_valid endpointValue7864_valid endpointPass7863_4
private theorem n7863_0_0j10 : SpanFeatureComponent (atomOwner ⟨7863,by decide⟩) 132 (⟨2175913,3276800,by decide,by decide⟩ : ℚ) (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7863_valid endpointValue7864_valid endpointPass7863_10
theorem atomReplay7863 : Numerics.SpanFeatureBounds (atomOwner ⟨7863,by decide⟩) (atomSpan ⟨7863,by decide⟩) (atomLeft ⟨7863,by decide⟩) (atomRight ⟨7863,by decide⟩) := by
  have hs : atomSpan ⟨7863,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7863,by decide⟩ = (⟨2175913,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7863,by decide⟩ = (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7863_0_0j0
  · exact n7863_0_0j1
  · exact n7863_0_0j2
  · exact n7863_0_0j3
  · exact n7863_0_0j4
  · exact n7863_0_0j5
  · exact n7863_0_0j6
  · exact n7863_0_0j7
  · exact n7863_0_0j8
  · exact n7863_0_0j9
  · exact n7863_0_0j10
private theorem n7864_0_0j0 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7864_0_0v (by simp) n7864_0_0t0
private theorem n7864_0_0j1 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7864_0_0v (by simp) n7864_0_0t1
private theorem n7864_0_0j2 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7864_0_0v (by simp) n7864_0_0t2
private theorem n7864_0_0j3 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7864_0_0v (by simp) n7864_0_0t3
private theorem n7864_0_0j5 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7864_0_0v (by simp) n7864_0_0t5
private theorem n7864_0_0j6 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7864_0_0v (fun _ => activeSpan132) n7864_0_0t6
private theorem n7864_0_0j7 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7864_0_0v (by simp) n7864_0_0t7
private theorem n7864_0_0j8 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7864_0_0v (by simp) n7864_0_0t8
private theorem n7864_0_0j9 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7864_0_0v (by simp) n7864_0_0t9
private theorem n7864_0_0j4 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7864_valid endpointValue7865_valid endpointPass7864_4
private theorem n7864_0_0j10 : SpanFeatureComponent (atomOwner ⟨7864,by decide⟩) 132 (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7864_valid endpointValue7865_valid endpointPass7864_10
theorem atomReplay7864 : Numerics.SpanFeatureBounds (atomOwner ⟨7864,by decide⟩) (atomSpan ⟨7864,by decide⟩) (atomLeft ⟨7864,by decide⟩) (atomRight ⟨7864,by decide⟩) := by
  have hs : atomSpan ⟨7864,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7864,by decide⟩ = (⟨30080178503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7864,by decide⟩ = (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7864_0_0j0
  · exact n7864_0_0j1
  · exact n7864_0_0j2
  · exact n7864_0_0j3
  · exact n7864_0_0j4
  · exact n7864_0_0j5
  · exact n7864_0_0j6
  · exact n7864_0_0j7
  · exact n7864_0_0j8
  · exact n7864_0_0j9
  · exact n7864_0_0j10
private theorem n7865_0_0j0 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7865_0_0v (by simp) n7865_0_0t0
private theorem n7865_0_0j1 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7865_0_0v (by simp) n7865_0_0t1
private theorem n7865_0_0j2 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7865_0_0v (by simp) n7865_0_0t2
private theorem n7865_0_0j3 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7865_0_0v (by simp) n7865_0_0t3
private theorem n7865_0_0j5 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7865_0_0v (by simp) n7865_0_0t5
private theorem n7865_0_0j6 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7865_0_0v (fun _ => activeSpan132) n7865_0_0t6
private theorem n7865_0_0j7 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7865_0_0v (by simp) n7865_0_0t7
private theorem n7865_0_0j8 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7865_0_0v (by simp) n7865_0_0t8
private theorem n7865_0_0j9 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7865_0_0v (by simp) n7865_0_0t9
private theorem n7865_0_0j4 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7865_valid endpointValue7866_valid endpointPass7865_4
private theorem n7865_0_0j10 : SpanFeatureComponent (atomOwner ⟨7865,by decide⟩) 132 (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7865_valid endpointValue7866_valid endpointPass7865_10
theorem atomReplay7865 : Numerics.SpanFeatureBounds (atomOwner ⟨7865,by decide⟩) (atomSpan ⟨7865,by decide⟩) (atomLeft ⟨7865,by decide⟩) (atomRight ⟨7865,by decide⟩) := by
  have hs : atomSpan ⟨7865,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7865,by decide⟩ = (⟨752013367,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7865,by decide⟩ = (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7865_0_0j0
  · exact n7865_0_0j1
  · exact n7865_0_0j2
  · exact n7865_0_0j3
  · exact n7865_0_0j4
  · exact n7865_0_0j5
  · exact n7865_0_0j6
  · exact n7865_0_0j7
  · exact n7865_0_0j8
  · exact n7865_0_0j9
  · exact n7865_0_0j10
private theorem n7866_0_0j0 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7866_0_0v (by simp) n7866_0_0t0
private theorem n7866_0_0j1 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7866_0_0v (by simp) n7866_0_0t1
private theorem n7866_0_0j2 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7866_0_0v (by simp) n7866_0_0t2
private theorem n7866_0_0j3 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7866_0_0v (by simp) n7866_0_0t3
private theorem n7866_0_0j5 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7866_0_0v (by simp) n7866_0_0t5
private theorem n7866_0_0j6 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7866_0_0v (fun _ => activeSpan132) n7866_0_0t6
private theorem n7866_0_0j7 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7866_0_0v (by simp) n7866_0_0t7
private theorem n7866_0_0j8 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7866_0_0v (by simp) n7866_0_0t8
private theorem n7866_0_0j9 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7866_0_0v (by simp) n7866_0_0t9
private theorem n7866_0_0j4 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7866_valid endpointValue7867_valid endpointPass7866_4
private theorem n7866_0_0j10 : SpanFeatureComponent (atomOwner ⟨7866,by decide⟩) 132 (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) (⟨470019437,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7866_valid endpointValue7867_valid endpointPass7866_10
theorem atomReplay7866 : Numerics.SpanFeatureBounds (atomOwner ⟨7866,by decide⟩) (atomSpan ⟨7866,by decide⟩) (atomLeft ⟨7866,by decide⟩) (atomRight ⟨7866,by decide⟩) := by
  have hs : atomSpan ⟨7866,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7866,by decide⟩ = (⟨1114107031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7866,by decide⟩ = (⟨470019437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7866_0_0j0
  · exact n7866_0_0j1
  · exact n7866_0_0j2
  · exact n7866_0_0j3
  · exact n7866_0_0j4
  · exact n7866_0_0j5
  · exact n7866_0_0j6
  · exact n7866_0_0j7
  · exact n7866_0_0j8
  · exact n7866_0_0j9
  · exact n7866_0_0j10
private theorem n7867_0_0j0 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7867_0_0v (by simp) n7867_0_0t0
private theorem n7867_0_0j1 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7867_0_0v (by simp) n7867_0_0t1
private theorem n7867_0_0j2 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7867_0_0v (by simp) n7867_0_0t2
private theorem n7867_0_0j3 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7867_0_0v (by simp) n7867_0_0t3
private theorem n7867_0_0j5 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7867_0_0v (by simp) n7867_0_0t5
private theorem n7867_0_0j6 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7867_0_0v (fun _ => activeSpan132) n7867_0_0t6
private theorem n7867_0_0j7 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7867_0_0v (by simp) n7867_0_0t7
private theorem n7867_0_0j8 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7867_0_0v (by simp) n7867_0_0t8
private theorem n7867_0_0j9 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7867_0_0v (by simp) n7867_0_0t9
private theorem n7867_0_0j4 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7867_valid endpointValue7868_valid endpointPass7867_4
private theorem n7867_0_0j10 : SpanFeatureComponent (atomOwner ⟨7867,by decide⟩) 132 (⟨470019437,707788800,by decide,by decide⟩ : ℚ) (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7867_valid endpointValue7868_valid endpointPass7867_10
theorem atomReplay7867 : Numerics.SpanFeatureBounds (atomOwner ⟨7867,by decide⟩) (atomSpan ⟨7867,by decide⟩) (atomLeft ⟨7867,by decide⟩) (atomRight ⟨7867,by decide⟩) := by
  have hs : atomSpan ⟨7867,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7867,by decide⟩ = (⟨470019437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7867,by decide⟩ = (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7867_0_0j0
  · exact n7867_0_0j1
  · exact n7867_0_0j2
  · exact n7867_0_0j3
  · exact n7867_0_0j4
  · exact n7867_0_0j5
  · exact n7867_0_0j6
  · exact n7867_0_0j7
  · exact n7867_0_0j8
  · exact n7867_0_0j9
  · exact n7867_0_0j10
private theorem n7868_0_0j0 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7868_0_0v (by simp) n7868_0_0t0
private theorem n7868_0_0j1 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7868_0_0v (by simp) n7868_0_0t1
private theorem n7868_0_0j2 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7868_0_0v (by simp) n7868_0_0t2
private theorem n7868_0_0j3 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7868_0_0v (by simp) n7868_0_0t3
private theorem n7868_0_0j5 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7868_0_0v (by simp) n7868_0_0t5
private theorem n7868_0_0j6 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7868_0_0v (fun _ => activeSpan132) n7868_0_0t6
private theorem n7868_0_0j7 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7868_0_0v (by simp) n7868_0_0t7
private theorem n7868_0_0j8 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7868_0_0v (by simp) n7868_0_0t8
private theorem n7868_0_0j9 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7868_0_0v (by simp) n7868_0_0t9
private theorem n7868_0_0j4 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7868_valid endpointValue7869_valid endpointPass7868_4
private theorem n7868_0_0j10 : SpanFeatureComponent (atomOwner ⟨7868,by decide⟩) 132 (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) (⟨139268283,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7868_valid endpointValue7869_valid endpointPass7868_10
theorem atomReplay7868 : Numerics.SpanFeatureBounds (atomOwner ⟨7868,by decide⟩) (atomSpan ⟨7868,by decide⟩) (atomLeft ⟨7868,by decide⟩) (atomRight ⟨7868,by decide⟩) := by
  have hs : atomSpan ⟨7868,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7868,by decide⟩ = (⟨30081597067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7868,by decide⟩ = (⟨139268283,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7868_0_0j0
  · exact n7868_0_0j1
  · exact n7868_0_0j2
  · exact n7868_0_0j3
  · exact n7868_0_0j4
  · exact n7868_0_0j5
  · exact n7868_0_0j6
  · exact n7868_0_0j7
  · exact n7868_0_0j8
  · exact n7868_0_0j9
  · exact n7868_0_0j10
private theorem n7869_0_0j0 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7869_0_0v (by simp) n7869_0_0t0
private theorem n7869_0_0j1 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7869_0_0v (by simp) n7869_0_0t1
private theorem n7869_0_0j2 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7869_0_0v (by simp) n7869_0_0t2
private theorem n7869_0_0j3 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7869_0_0v (by simp) n7869_0_0t3
private theorem n7869_0_0j5 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7869_0_0v (by simp) n7869_0_0t5
private theorem n7869_0_0j6 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7869_0_0v (fun _ => activeSpan132) n7869_0_0t6
private theorem n7869_0_0j7 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7869_0_0v (by simp) n7869_0_0t7
private theorem n7869_0_0j8 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7869_0_0v (by simp) n7869_0_0t8
private theorem n7869_0_0j9 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7869_0_0v (by simp) n7869_0_0t9
private theorem n7869_0_0j4 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7869_valid endpointValue7870_valid endpointPass7869_4
private theorem n7869_0_0j10 : SpanFeatureComponent (atomOwner ⟨7869,by decide⟩) 132 (⟨139268283,209715200,by decide,by decide⟩ : ℚ) (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7869_valid endpointValue7870_valid endpointPass7869_10
theorem atomReplay7869 : Numerics.SpanFeatureBounds (atomOwner ⟨7869,by decide⟩) (atomSpan ⟨7869,by decide⟩) (atomLeft ⟨7869,by decide⟩) (atomRight ⟨7869,by decide⟩) := by
  have hs : atomSpan ⟨7869,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7869,by decide⟩ = (⟨139268283,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7869,by decide⟩ = (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7869_0_0j0
  · exact n7869_0_0j1
  · exact n7869_0_0j2
  · exact n7869_0_0j3
  · exact n7869_0_0j4
  · exact n7869_0_0j5
  · exact n7869_0_0j6
  · exact n7869_0_0j7
  · exact n7869_0_0j8
  · exact n7869_0_0j9
  · exact n7869_0_0j10
private theorem n7870_0_0j0 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7870_0_0v (by simp) n7870_0_0t0
private theorem n7870_0_0j1 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7870_0_0v (by simp) n7870_0_0t1
private theorem n7870_0_0j2 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7870_0_0v (by simp) n7870_0_0t2
private theorem n7870_0_0j3 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7870_0_0v (by simp) n7870_0_0t3
private theorem n7870_0_0j5 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7870_0_0v (by simp) n7870_0_0t5
private theorem n7870_0_0j6 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7870_0_0v (fun _ => activeSpan132) n7870_0_0t6
private theorem n7870_0_0j7 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7870_0_0v (by simp) n7870_0_0t7
private theorem n7870_0_0j8 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7870_0_0v (by simp) n7870_0_0t8
private theorem n7870_0_0j9 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7870_0_0v (by simp) n7870_0_0t9
private theorem n7870_0_0j4 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7870_valid endpointValue7871_valid endpointPass7870_4
private theorem n7870_0_0j10 : SpanFeatureComponent (atomOwner ⟨7870,by decide⟩) 132 (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) (⟨7344397,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7870_valid endpointValue7871_valid endpointPass7870_10
theorem atomReplay7870 : Numerics.SpanFeatureBounds (atomOwner ⟨7870,by decide⟩) (atomSpan ⟨7870,by decide⟩) (atomLeft ⟨7870,by decide⟩) (atomRight ⟨7870,by decide⟩) := by
  have hs : atomSpan ⟨7870,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7870,by decide⟩ = (⟨6016460029,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7870,by decide⟩ = (⟨7344397,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7870_0_0j0
  · exact n7870_0_0j1
  · exact n7870_0_0j2
  · exact n7870_0_0j3
  · exact n7870_0_0j4
  · exact n7870_0_0j5
  · exact n7870_0_0j6
  · exact n7870_0_0j7
  · exact n7870_0_0j8
  · exact n7870_0_0j9
  · exact n7870_0_0j10
private theorem n7871_0_0j0 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7871_0_0v (by simp) n7871_0_0t0
private theorem n7871_0_0j1 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7871_0_0v (by simp) n7871_0_0t1
private theorem n7871_0_0j2 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7871_0_0v (by simp) n7871_0_0t2
private theorem n7871_0_0j3 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7871_0_0v (by simp) n7871_0_0t3
private theorem n7871_0_0j5 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7871_0_0v (by simp) n7871_0_0t5
private theorem n7871_0_0j6 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7871_0_0v (fun _ => activeSpan132) n7871_0_0t6
private theorem n7871_0_0j7 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7871_0_0v (by simp) n7871_0_0t7
private theorem n7871_0_0j8 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7871_0_0v (by simp) n7871_0_0t8
private theorem n7871_0_0j9 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7871_0_0v (by simp) n7871_0_0t9
private theorem n7871_0_0j4 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7871_valid endpointValue7872_valid endpointPass7871_4
private theorem n7871_0_0j10 : SpanFeatureComponent (atomOwner ⟨7871,by decide⟩) 132 (⟨7344397,11059200,by decide,by decide⟩ : ℚ) (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7871_valid endpointValue7872_valid endpointPass7871_10
theorem atomReplay7871 : Numerics.SpanFeatureBounds (atomOwner ⟨7871,by decide⟩) (atomSpan ⟨7871,by decide⟩) (atomLeft ⟨7871,by decide⟩) (atomRight ⟨7871,by decide⟩) := by
  have hs : atomSpan ⟨7871,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7871,by decide⟩ = (⟨7344397,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7871,by decide⟩ = (⟨1114185149,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7871_0_0j0
  · exact n7871_0_0j1
  · exact n7871_0_0j2
  · exact n7871_0_0j3
  · exact n7871_0_0j4
  · exact n7871_0_0j5
  · exact n7871_0_0j6
  · exact n7871_0_0j7
  · exact n7871_0_0j8
  · exact n7871_0_0j9
  · exact n7871_0_0j10

theorem replayPart245 : CoversIndices AtomReplayed 7840 7872 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7840 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7840
  · intro h
    exact atomReplay7841
  · intro h
    exact atomReplay7842
  · intro h
    exact atomReplay7843
  · intro h
    exact atomReplay7844
  · intro h
    exact atomReplay7845
  · intro h
    exact atomReplay7846
  · intro h
    exact atomReplay7847
  · intro h
    exact atomReplay7848
  · intro h
    exact atomReplay7849
  · intro h
    exact atomReplay7850
  · intro h
    exact atomReplay7851
  · intro h
    exact atomReplay7852
  · intro h
    exact atomReplay7853
  · intro h
    exact atomReplay7854
  · intro h
    exact atomReplay7855
  · intro h
    exact atomReplay7856
  · intro h
    exact atomReplay7857
  · intro h
    exact atomReplay7858
  · intro h
    exact atomReplay7859
  · intro h
    exact atomReplay7860
  · intro h
    exact atomReplay7861
  · intro h
    exact atomReplay7862
  · intro h
    exact atomReplay7863
  · intro h
    exact atomReplay7864
  · intro h
    exact atomReplay7865
  · intro h
    exact atomReplay7866
  · intro h
    exact atomReplay7867
  · intro h
    exact atomReplay7868
  · intro h
    exact atomReplay7869
  · intro h
    exact atomReplay7870
  · intro h
    exact atomReplay7871
end Frankl.CertificateFeature
