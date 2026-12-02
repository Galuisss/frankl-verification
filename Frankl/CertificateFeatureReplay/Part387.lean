import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part387
import Frankl.CertificateFeatureReplay.Part385
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12384_0_0j0 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12384_0_0v (by simp) n12384_0_0t0
private theorem n12384_0_0j1 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12384_0_0v (by simp) n12384_0_0t1
private theorem n12384_0_0j2 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12384_0_0v (by simp) n12384_0_0t2
private theorem n12384_0_0j3 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12384_0_0v (by simp) n12384_0_0t3
private theorem n12384_0_0j5 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12384_0_0v (by simp) n12384_0_0t5
private theorem n12384_0_0j6 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12384_0_0v (fun _ => activeSpan141) n12384_0_0t6
private theorem n12384_0_0j7 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12384_0_0v (by simp) n12384_0_0t7
private theorem n12384_0_0j8 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12384_0_0v (by simp) n12384_0_0t8
private theorem n12384_0_0j9 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12384_0_0v (by simp) n12384_0_0t9
private theorem n12384_0_0j4 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12384_valid endpointValue12385_valid endpointPass12384_4
private theorem n12384_0_0j10 : SpanFeatureComponent (atomOwner ⟨12384,by decide⟩) 141 (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) (⟨148081929,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12384_valid endpointValue12385_valid endpointPass12384_10
theorem atomReplay12384 : Numerics.SpanFeatureBounds (atomOwner ⟨12384,by decide⟩) (atomSpan ⟨12384,by decide⟩) (atomLeft ⟨12384,by decide⟩) (atomRight ⟨12384,by decide⟩) := by
  have hs : atomSpan ⟨12384,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12384,by decide⟩ = (⟨31985322247,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12384,by decide⟩ = (⟨148081929,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12384_0_0j0
  · exact n12384_0_0j1
  · exact n12384_0_0j2
  · exact n12384_0_0j3
  · exact n12384_0_0j4
  · exact n12384_0_0j5
  · exact n12384_0_0j6
  · exact n12384_0_0j7
  · exact n12384_0_0j8
  · exact n12384_0_0j9
  · exact n12384_0_0j10
private theorem n12385_0_0j0 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12385_0_0v (by simp) n12385_0_0t0
private theorem n12385_0_0j1 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12385_0_0v (by simp) n12385_0_0t1
private theorem n12385_0_0j2 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12385_0_0v (by simp) n12385_0_0t2
private theorem n12385_0_0j3 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12385_0_0v (by simp) n12385_0_0t3
private theorem n12385_0_0j5 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12385_0_0v (by simp) n12385_0_0t5
private theorem n12385_0_0j6 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12385_0_0v (fun _ => activeSpan141) n12385_0_0t6
private theorem n12385_0_0j7 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12385_0_0v (by simp) n12385_0_0t7
private theorem n12385_0_0j8 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12385_0_0v (by simp) n12385_0_0t8
private theorem n12385_0_0j9 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12385_0_0v (by simp) n12385_0_0t9
private theorem n12385_0_0j4 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12385_valid endpointValue12386_valid endpointPass12385_4
private theorem n12385_0_0j10 : SpanFeatureComponent (atomOwner ⟨12385,by decide⟩) 141 (⟨148081929,209715200,by decide,by decide⟩ : ℚ) (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12385_valid endpointValue12386_valid endpointPass12385_10
theorem atomReplay12385 : Numerics.SpanFeatureBounds (atomOwner ⟨12385,by decide⟩) (atomSpan ⟨12385,by decide⟩) (atomLeft ⟨12385,by decide⟩) (atomRight ⟨12385,by decide⟩) := by
  have hs : atomSpan ⟨12385,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12385,by decide⟩ = (⟨148081929,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12385,by decide⟩ = (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12385_0_0j0
  · exact n12385_0_0j1
  · exact n12385_0_0j2
  · exact n12385_0_0j3
  · exact n12385_0_0j4
  · exact n12385_0_0j5
  · exact n12385_0_0j6
  · exact n12385_0_0j7
  · exact n12385_0_0j8
  · exact n12385_0_0j9
  · exact n12385_0_0j10
private theorem n12386_0_0j0 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12386_0_0v (by simp) n12386_0_0t0
private theorem n12386_0_0j1 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12386_0_0v (by simp) n12386_0_0t1
private theorem n12386_0_0j2 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12386_0_0v (by simp) n12386_0_0t2
private theorem n12386_0_0j3 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12386_0_0v (by simp) n12386_0_0t3
private theorem n12386_0_0j5 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12386_0_0v (by simp) n12386_0_0t5
private theorem n12386_0_0j6 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12386_0_0v (fun _ => activeSpan141) n12386_0_0t6
private theorem n12386_0_0j7 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12386_0_0v (by simp) n12386_0_0t7
private theorem n12386_0_0j8 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12386_0_0v (by simp) n12386_0_0t8
private theorem n12386_0_0j9 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12386_0_0v (by simp) n12386_0_0t9
private theorem n12386_0_0j4 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12386_valid endpointValue12387_valid endpointPass12386_4
private theorem n12386_0_0j10 : SpanFeatureComponent (atomOwner ⟨12386,by decide⟩) 141 (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) (⟨499788253,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12386_valid endpointValue12387_valid endpointPass12386_10
theorem atomReplay12386 : Numerics.SpanFeatureBounds (atomOwner ⟨12386,by decide⟩) (atomSpan ⟨12386,by decide⟩) (atomLeft ⟨12386,by decide⟩) (atomRight ⟨12386,by decide⟩) := by
  have hs : atomSpan ⟨12386,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12386,by decide⟩ = (⟨31986071981,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12386,by decide⟩ = (⟨499788253,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12386_0_0j0
  · exact n12386_0_0j1
  · exact n12386_0_0j2
  · exact n12386_0_0j3
  · exact n12386_0_0j4
  · exact n12386_0_0j5
  · exact n12386_0_0j6
  · exact n12386_0_0j7
  · exact n12386_0_0j8
  · exact n12386_0_0j9
  · exact n12386_0_0j10
private theorem n12387_0_0j0 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12387_0_0v (by simp) n12387_0_0t0
private theorem n12387_0_0j1 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12387_0_0v (by simp) n12387_0_0t1
private theorem n12387_0_0j2 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12387_0_0v (by simp) n12387_0_0t2
private theorem n12387_0_0j3 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12387_0_0v (by simp) n12387_0_0t3
private theorem n12387_0_0j5 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12387_0_0v (by simp) n12387_0_0t5
private theorem n12387_0_0j6 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12387_0_0v (fun _ => activeSpan141) n12387_0_0t6
private theorem n12387_0_0j7 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12387_0_0v (by simp) n12387_0_0t7
private theorem n12387_0_0j8 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12387_0_0v (by simp) n12387_0_0t8
private theorem n12387_0_0j9 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12387_0_0v (by simp) n12387_0_0t9
private theorem n12387_0_0j4 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12387_valid endpointValue12388_valid endpointPass12387_4
private theorem n12387_0_0j10 : SpanFeatureComponent (atomOwner ⟨12387,by decide⟩) 141 (⟨499788253,707788800,by decide,by decide⟩ : ℚ) (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12387_valid endpointValue12388_valid endpointPass12387_10
theorem atomReplay12387 : Numerics.SpanFeatureBounds (atomOwner ⟨12387,by decide⟩) (atomSpan ⟨12387,by decide⟩) (atomLeft ⟨12387,by decide⟩) (atomRight ⟨12387,by decide⟩) := by
  have hs : atomSpan ⟨12387,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12387,by decide⟩ = (⟨499788253,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12387,by decide⟩ = (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12387_0_0j0
  · exact n12387_0_0j1
  · exact n12387_0_0j2
  · exact n12387_0_0j3
  · exact n12387_0_0j4
  · exact n12387_0_0j5
  · exact n12387_0_0j6
  · exact n12387_0_0j7
  · exact n12387_0_0j8
  · exact n12387_0_0j9
  · exact n12387_0_0j10
private theorem n12388_0_0j0 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12388_0_0v (by simp) n12388_0_0t0
private theorem n12388_0_0j1 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12388_0_0v (by simp) n12388_0_0t1
private theorem n12388_0_0j2 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12388_0_0v (by simp) n12388_0_0t2
private theorem n12388_0_0j3 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12388_0_0v (by simp) n12388_0_0t3
private theorem n12388_0_0j5 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12388_0_0v (by simp) n12388_0_0t5
private theorem n12388_0_0j6 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12388_0_0v (fun _ => activeSpan141) n12388_0_0t6
private theorem n12388_0_0j7 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12388_0_0v (by simp) n12388_0_0t7
private theorem n12388_0_0j8 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12388_0_0v (by simp) n12388_0_0t8
private theorem n12388_0_0j9 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12388_0_0v (by simp) n12388_0_0t9
private theorem n12388_0_0j4 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12388_valid endpointValue12389_valid endpointPass12388_4
private theorem n12388_0_0j10 : SpanFeatureComponent (atomOwner ⟨12388,by decide⟩) 141 (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12388_valid endpointValue12389_valid endpointPass12388_10
theorem atomReplay12388 : Numerics.SpanFeatureBounds (atomOwner ⟨12388,by decide⟩) (atomSpan ⟨12388,by decide⟩) (atomLeft ⟨12388,by decide⟩) (atomRight ⟨12388,by decide⟩) := by
  have hs : atomSpan ⟨12388,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12388,by decide⟩ = (⟨1184697233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12388,by decide⟩ = (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12388_0_0j0
  · exact n12388_0_0j1
  · exact n12388_0_0j2
  · exact n12388_0_0j3
  · exact n12388_0_0j4
  · exact n12388_0_0j5
  · exact n12388_0_0j6
  · exact n12388_0_0j7
  · exact n12388_0_0j8
  · exact n12388_0_0j9
  · exact n12388_0_0j10
private theorem n12389_0_0j0 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12389_0_0v (by simp) n12389_0_0t0
private theorem n12389_0_0j1 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12389_0_0v (by simp) n12389_0_0t1
private theorem n12389_0_0j2 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12389_0_0v (by simp) n12389_0_0t2
private theorem n12389_0_0j3 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12389_0_0v (by simp) n12389_0_0t3
private theorem n12389_0_0j5 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12389_0_0v (by simp) n12389_0_0t5
private theorem n12389_0_0j6 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12389_0_0v (fun _ => activeSpan141) n12389_0_0t6
private theorem n12389_0_0j7 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12389_0_0v (by simp) n12389_0_0t7
private theorem n12389_0_0j8 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12389_0_0v (by simp) n12389_0_0t8
private theorem n12389_0_0j9 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12389_0_0v (by simp) n12389_0_0t9
private theorem n12389_0_0j4 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12389_valid endpointValue12390_valid endpointPass12389_4
private theorem n12389_0_0j10 : SpanFeatureComponent (atomOwner ⟨12389,by decide⟩) 141 (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12389_valid endpointValue12390_valid endpointPass12389_10
theorem atomReplay12389 : Numerics.SpanFeatureBounds (atomOwner ⟨12389,by decide⟩) (atomSpan ⟨12389,by decide⟩) (atomLeft ⟨12389,by decide⟩) (atomRight ⟨12389,by decide⟩) := by
  have hs : atomSpan ⟨12389,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12389,by decide⟩ = (⟨3998400409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12389,by decide⟩ = (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12389_0_0j0
  · exact n12389_0_0j1
  · exact n12389_0_0j2
  · exact n12389_0_0j3
  · exact n12389_0_0j4
  · exact n12389_0_0j5
  · exact n12389_0_0j6
  · exact n12389_0_0j7
  · exact n12389_0_0j8
  · exact n12389_0_0j9
  · exact n12389_0_0j10
private theorem n12390_0_0j0 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12390_0_0v (by simp) n12390_0_0t0
private theorem n12390_0_0j1 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12390_0_0v (by simp) n12390_0_0t1
private theorem n12390_0_0j2 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12390_0_0v (by simp) n12390_0_0t2
private theorem n12390_0_0j3 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12390_0_0v (by simp) n12390_0_0t3
private theorem n12390_0_0j5 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12390_0_0v (by simp) n12390_0_0t5
private theorem n12390_0_0j6 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12390_0_0v (fun _ => activeSpan141) n12390_0_0t6
private theorem n12390_0_0j7 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12390_0_0v (by simp) n12390_0_0t7
private theorem n12390_0_0j8 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12390_0_0v (by simp) n12390_0_0t8
private theorem n12390_0_0j9 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12390_0_0v (by simp) n12390_0_0t9
private theorem n12390_0_0j4 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12390_valid endpointValue12391_valid endpointPass12390_4
private theorem n12390_0_0j10 : SpanFeatureComponent (atomOwner ⟨12390,by decide⟩) 141 (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) (⟨289243,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12390_valid endpointValue12391_valid endpointPass12390_10
theorem atomReplay12390 : Numerics.SpanFeatureBounds (atomOwner ⟨12390,by decide⟩) (atomSpan ⟨12390,by decide⟩) (atomLeft ⟨12390,by decide⟩) (atomRight ⟨12390,by decide⟩) := by
  have hs : atomSpan ⟨12390,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12390,by decide⟩ = (⟨31987582129,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12390,by decide⟩ = (⟨289243,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12390_0_0j0
  · exact n12390_0_0j1
  · exact n12390_0_0j2
  · exact n12390_0_0j3
  · exact n12390_0_0j4
  · exact n12390_0_0j5
  · exact n12390_0_0j6
  · exact n12390_0_0j7
  · exact n12390_0_0j8
  · exact n12390_0_0j9
  · exact n12390_0_0j10
private theorem n12391_0_0j0 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12391_0_0v (by simp) n12391_0_0t0
private theorem n12391_0_0j1 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12391_0_0v (by simp) n12391_0_0t1
private theorem n12391_0_0j2 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12391_0_0v (by simp) n12391_0_0t2
private theorem n12391_0_0j3 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12391_0_0v (by simp) n12391_0_0t3
private theorem n12391_0_0j5 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12391_0_0v (by simp) n12391_0_0t5
private theorem n12391_0_0j6 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12391_0_0v (fun _ => activeSpan141) n12391_0_0t6
private theorem n12391_0_0j7 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12391_0_0v (by simp) n12391_0_0t7
private theorem n12391_0_0j8 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12391_0_0v (by simp) n12391_0_0t8
private theorem n12391_0_0j9 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12391_0_0v (by simp) n12391_0_0t9
private theorem n12391_0_0j4 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12391_valid endpointValue12392_valid endpointPass12391_4
private theorem n12391_0_0j10 : SpanFeatureComponent (atomOwner ⟨12391,by decide⟩) 141 (⟨289243,409600,by decide,by decide⟩ : ℚ) (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12391_valid endpointValue12392_valid endpointPass12391_10
theorem atomReplay12391 : Numerics.SpanFeatureBounds (atomOwner ⟨12391,by decide⟩) (atomSpan ⟨12391,by decide⟩) (atomLeft ⟨12391,by decide⟩) (atomRight ⟨12391,by decide⟩) := by
  have hs : atomSpan ⟨12391,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12391,by decide⟩ = (⟨289243,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12391,by decide⟩ = (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12391_0_0j0
  · exact n12391_0_0j1
  · exact n12391_0_0j2
  · exact n12391_0_0j3
  · exact n12391_0_0j4
  · exact n12391_0_0j5
  · exact n12391_0_0j6
  · exact n12391_0_0j7
  · exact n12391_0_0j8
  · exact n12391_0_0j9
  · exact n12391_0_0j10
private theorem n12392_0_0j0 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12392_0_0v (by simp) n12392_0_0t0
private theorem n12392_0_0j1 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12392_0_0v (by simp) n12392_0_0t1
private theorem n12392_0_0j2 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12392_0_0v (by simp) n12392_0_0t2
private theorem n12392_0_0j3 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12392_0_0v (by simp) n12392_0_0t3
private theorem n12392_0_0j5 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12392_0_0v (by simp) n12392_0_0t5
private theorem n12392_0_0j6 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12392_0_0v (fun _ => activeSpan141) n12392_0_0t6
private theorem n12392_0_0j7 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12392_0_0v (by simp) n12392_0_0t7
private theorem n12392_0_0j8 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12392_0_0v (by simp) n12392_0_0t8
private theorem n12392_0_0j9 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12392_0_0v (by simp) n12392_0_0t9
private theorem n12392_0_0j4 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12392_valid endpointValue12393_valid endpointPass12392_4
private theorem n12392_0_0j10 : SpanFeatureComponent (atomOwner ⟨12392,by decide⟩) 141 (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12392_valid endpointValue12393_valid endpointPass12392_10
theorem atomReplay12392 : Numerics.SpanFeatureBounds (atomOwner ⟨12392,by decide⟩) (atomSpan ⟨12392,by decide⟩) (atomLeft ⟨12392,by decide⟩) (atomRight ⟨12392,by decide⟩) := by
  have hs : atomSpan ⟨12392,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12392,by decide⟩ = (⟨31988342447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12392,by decide⟩ = (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12392_0_0j0
  · exact n12392_0_0j1
  · exact n12392_0_0j2
  · exact n12392_0_0j3
  · exact n12392_0_0j4
  · exact n12392_0_0j5
  · exact n12392_0_0j6
  · exact n12392_0_0j7
  · exact n12392_0_0j8
  · exact n12392_0_0j9
  · exact n12392_0_0j10
private theorem n12393_0_0j0 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12393_0_0v (by simp) n12393_0_0t0
private theorem n12393_0_0j1 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12393_0_0v (by simp) n12393_0_0t1
private theorem n12393_0_0j2 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12393_0_0v (by simp) n12393_0_0t2
private theorem n12393_0_0j3 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12393_0_0v (by simp) n12393_0_0t3
private theorem n12393_0_0j5 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12393_0_0v (by simp) n12393_0_0t5
private theorem n12393_0_0j6 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12393_0_0v (fun _ => activeSpan141) n12393_0_0t6
private theorem n12393_0_0j7 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12393_0_0v (by simp) n12393_0_0t7
private theorem n12393_0_0j8 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12393_0_0v (by simp) n12393_0_0t8
private theorem n12393_0_0j9 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12393_0_0v (by simp) n12393_0_0t9
private theorem n12393_0_0j4 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12393_valid endpointValue12394_valid endpointPass12393_4
private theorem n12393_0_0j10 : SpanFeatureComponent (atomOwner ⟨12393,by decide⟩) 141 (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12393_valid endpointValue12394_valid endpointPass12393_10
theorem atomReplay12393 : Numerics.SpanFeatureBounds (atomOwner ⟨12393,by decide⟩) (atomSpan ⟨12393,by decide⟩) (atomLeft ⟨12393,by decide⟩) (atomRight ⟨12393,by decide⟩) := by
  have hs : atomSpan ⟨12393,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12393,by decide⟩ = (⟨3998590487,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12393,by decide⟩ = (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12393_0_0j0
  · exact n12393_0_0j1
  · exact n12393_0_0j2
  · exact n12393_0_0j3
  · exact n12393_0_0j4
  · exact n12393_0_0j5
  · exact n12393_0_0j6
  · exact n12393_0_0j7
  · exact n12393_0_0j8
  · exact n12393_0_0j9
  · exact n12393_0_0j10
private theorem n12394_0_0j0 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12394_0_0v (by simp) n12394_0_0t0
private theorem n12394_0_0j1 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12394_0_0v (by simp) n12394_0_0t1
private theorem n12394_0_0j2 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12394_0_0v (by simp) n12394_0_0t2
private theorem n12394_0_0j3 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12394_0_0v (by simp) n12394_0_0t3
private theorem n12394_0_0j5 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12394_0_0v (by simp) n12394_0_0t5
private theorem n12394_0_0j6 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12394_0_0v (fun _ => activeSpan141) n12394_0_0t6
private theorem n12394_0_0j7 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12394_0_0v (by simp) n12394_0_0t7
private theorem n12394_0_0j8 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12394_0_0v (by simp) n12394_0_0t8
private theorem n12394_0_0j9 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12394_0_0v (by simp) n12394_0_0t9
private theorem n12394_0_0j4 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12394_valid endpointValue12395_valid endpointPass12394_4
private theorem n12394_0_0j10 : SpanFeatureComponent (atomOwner ⟨12394,by decide⟩) 141 (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) (⟨499835771,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12394_valid endpointValue12395_valid endpointPass12394_10
theorem atomReplay12394 : Numerics.SpanFeatureBounds (atomOwner ⟨12394,by decide⟩) (atomSpan ⟨12394,by decide⟩) (atomLeft ⟨12394,by decide⟩) (atomRight ⟨12394,by decide⟩) := by
  have hs : atomSpan ⟨12394,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12394,by decide⟩ = (⟨1184781711,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12394,by decide⟩ = (⟨499835771,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12394_0_0j0
  · exact n12394_0_0j1
  · exact n12394_0_0j2
  · exact n12394_0_0j3
  · exact n12394_0_0j4
  · exact n12394_0_0j5
  · exact n12394_0_0j6
  · exact n12394_0_0j7
  · exact n12394_0_0j8
  · exact n12394_0_0j9
  · exact n12394_0_0j10
private theorem n12395_0_0j0 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12395_0_0v (by simp) n12395_0_0t0
private theorem n12395_0_0j1 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12395_0_0v (by simp) n12395_0_0t1
private theorem n12395_0_0j2 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12395_0_0v (by simp) n12395_0_0t2
private theorem n12395_0_0j3 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12395_0_0v (by simp) n12395_0_0t3
private theorem n12395_0_0j5 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12395_0_0v (by simp) n12395_0_0t5
private theorem n12395_0_0j6 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12395_0_0v (fun _ => activeSpan141) n12395_0_0t6
private theorem n12395_0_0j7 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12395_0_0v (by simp) n12395_0_0t7
private theorem n12395_0_0j8 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12395_0_0v (by simp) n12395_0_0t8
private theorem n12395_0_0j9 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12395_0_0v (by simp) n12395_0_0t9
private theorem n12395_0_0j4 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12395_valid endpointValue12396_valid endpointPass12395_4
private theorem n12395_0_0j10 : SpanFeatureComponent (atomOwner ⟨12395,by decide⟩) 141 (⟨499835771,707788800,by decide,by decide⟩ : ℚ) (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12395_valid endpointValue12396_valid endpointPass12395_10
theorem atomReplay12395 : Numerics.SpanFeatureBounds (atomOwner ⟨12395,by decide⟩) (atomSpan ⟨12395,by decide⟩) (atomLeft ⟨12395,by decide⟩) (atomRight ⟨12395,by decide⟩) := by
  have hs : atomSpan ⟨12395,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12395,by decide⟩ = (⟨499835771,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12395,by decide⟩ = (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12395_0_0j0
  · exact n12395_0_0j1
  · exact n12395_0_0j2
  · exact n12395_0_0j3
  · exact n12395_0_0j4
  · exact n12395_0_0j5
  · exact n12395_0_0j6
  · exact n12395_0_0j7
  · exact n12395_0_0j8
  · exact n12395_0_0j9
  · exact n12395_0_0j10
private theorem n12396_0_0j0 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12396_0_0v (by simp) n12396_0_0t0
private theorem n12396_0_0j1 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12396_0_0v (by simp) n12396_0_0t1
private theorem n12396_0_0j2 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12396_0_0v (by simp) n12396_0_0t2
private theorem n12396_0_0j3 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12396_0_0v (by simp) n12396_0_0t3
private theorem n12396_0_0j5 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12396_0_0v (by simp) n12396_0_0t5
private theorem n12396_0_0j6 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12396_0_0v (fun _ => activeSpan141) n12396_0_0t6
private theorem n12396_0_0j7 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12396_0_0v (by simp) n12396_0_0t7
private theorem n12396_0_0j8 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12396_0_0v (by simp) n12396_0_0t8
private theorem n12396_0_0j9 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12396_0_0v (by simp) n12396_0_0t9
private theorem n12396_0_0j4 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12396_valid endpointValue12397_valid endpointPass12396_4
private theorem n12396_0_0j10 : SpanFeatureComponent (atomOwner ⟨12396,by decide⟩) 141 (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) (⟨148103047,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12396_valid endpointValue12397_valid endpointPass12396_10
theorem atomReplay12396 : Numerics.SpanFeatureBounds (atomOwner ⟨12396,by decide⟩) (atomSpan ⟨12396,by decide⟩) (atomLeft ⟨12396,by decide⟩) (atomRight ⟨12396,by decide⟩) := by
  have hs : atomSpan ⟨12396,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12396,by decide⟩ = (⟨31989873331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12396,by decide⟩ = (⟨148103047,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12396_0_0j0
  · exact n12396_0_0j1
  · exact n12396_0_0j2
  · exact n12396_0_0j3
  · exact n12396_0_0j4
  · exact n12396_0_0j5
  · exact n12396_0_0j6
  · exact n12396_0_0j7
  · exact n12396_0_0j8
  · exact n12396_0_0j9
  · exact n12396_0_0j10
private theorem n12397_0_0j0 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12397_0_0v (by simp) n12397_0_0t0
private theorem n12397_0_0j1 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12397_0_0v (by simp) n12397_0_0t1
private theorem n12397_0_0j2 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12397_0_0v (by simp) n12397_0_0t2
private theorem n12397_0_0j3 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12397_0_0v (by simp) n12397_0_0t3
private theorem n12397_0_0j5 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12397_0_0v (by simp) n12397_0_0t5
private theorem n12397_0_0j6 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12397_0_0v (fun _ => activeSpan141) n12397_0_0t6
private theorem n12397_0_0j7 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12397_0_0v (by simp) n12397_0_0t7
private theorem n12397_0_0j8 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12397_0_0v (by simp) n12397_0_0t8
private theorem n12397_0_0j9 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12397_0_0v (by simp) n12397_0_0t9
private theorem n12397_0_0j4 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12397_valid endpointValue12398_valid endpointPass12397_4
private theorem n12397_0_0j10 : SpanFeatureComponent (atomOwner ⟨12397,by decide⟩) 141 (⟨148103047,209715200,by decide,by decide⟩ : ℚ) (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12397_valid endpointValue12398_valid endpointPass12397_10
theorem atomReplay12397 : Numerics.SpanFeatureBounds (atomOwner ⟨12397,by decide⟩) (atomSpan ⟨12397,by decide⟩) (atomLeft ⟨12397,by decide⟩) (atomRight ⟨12397,by decide⟩) := by
  have hs : atomSpan ⟨12397,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12397,by decide⟩ = (⟨148103047,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12397,by decide⟩ = (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12397_0_0j0
  · exact n12397_0_0j1
  · exact n12397_0_0j2
  · exact n12397_0_0j3
  · exact n12397_0_0j4
  · exact n12397_0_0j5
  · exact n12397_0_0j6
  · exact n12397_0_0j7
  · exact n12397_0_0j8
  · exact n12397_0_0j9
  · exact n12397_0_0j10
private theorem n12398_0_0j0 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12398_0_0v (by simp) n12398_0_0t0
private theorem n12398_0_0j1 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12398_0_0v (by simp) n12398_0_0t1
private theorem n12398_0_0j2 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12398_0_0v (by simp) n12398_0_0t2
private theorem n12398_0_0j3 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12398_0_0v (by simp) n12398_0_0t3
private theorem n12398_0_0j5 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12398_0_0v (by simp) n12398_0_0t5
private theorem n12398_0_0j6 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12398_0_0v (fun _ => activeSpan141) n12398_0_0t6
private theorem n12398_0_0j7 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12398_0_0v (by simp) n12398_0_0t7
private theorem n12398_0_0j8 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12398_0_0v (by simp) n12398_0_0t8
private theorem n12398_0_0j9 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12398_0_0v (by simp) n12398_0_0t9
private theorem n12398_0_0j4 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12398_valid endpointValue12399_valid endpointPass12398_4
private theorem n12398_0_0j10 : SpanFeatureComponent (atomOwner ⟨12398,by decide⟩) 141 (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) (⟨62482481,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12398_valid endpointValue12399_valid endpointPass12398_10
theorem atomReplay12398 : Numerics.SpanFeatureBounds (atomOwner ⟨12398,by decide⟩) (atomSpan ⟨12398,by decide⟩) (atomLeft ⟨12398,by decide⟩) (atomRight ⟨12398,by decide⟩) := by
  have hs : atomSpan ⟨12398,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12398,by decide⟩ = (⟨31990643801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12398,by decide⟩ = (⟨62482481,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12398_0_0j0
  · exact n12398_0_0j1
  · exact n12398_0_0j2
  · exact n12398_0_0j3
  · exact n12398_0_0j4
  · exact n12398_0_0j5
  · exact n12398_0_0j6
  · exact n12398_0_0j7
  · exact n12398_0_0j8
  · exact n12398_0_0j9
  · exact n12398_0_0j10
private theorem n12399_0_0j0 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12399_0_0v (by simp) n12399_0_0t0
private theorem n12399_0_0j1 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12399_0_0v (by simp) n12399_0_0t1
private theorem n12399_0_0j2 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12399_0_0v (by simp) n12399_0_0t2
private theorem n12399_0_0j3 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12399_0_0v (by simp) n12399_0_0t3
private theorem n12399_0_0j5 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12399_0_0v (by simp) n12399_0_0t5
private theorem n12399_0_0j6 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12399_0_0v (fun _ => activeSpan141) n12399_0_0t6
private theorem n12399_0_0j7 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12399_0_0v (by simp) n12399_0_0t7
private theorem n12399_0_0j8 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12399_0_0v (by simp) n12399_0_0t8
private theorem n12399_0_0j9 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12399_0_0v (by simp) n12399_0_0t9
private theorem n12399_0_0j4 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12399_valid endpointValue12400_valid endpointPass12399_4
private theorem n12399_0_0j10 : SpanFeatureComponent (atomOwner ⟨12399,by decide⟩) 141 (⟨62482481,88473600,by decide,by decide⟩ : ℚ) (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12399_valid endpointValue12400_valid endpointPass12399_10
theorem atomReplay12399 : Numerics.SpanFeatureBounds (atomOwner ⟨12399,by decide⟩) (atomSpan ⟨12399,by decide⟩) (atomLeft ⟨12399,by decide⟩) (atomRight ⟨12399,by decide⟩) := by
  have hs : atomSpan ⟨12399,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12399,by decide⟩ = (⟨62482481,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12399,by decide⟩ = (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12399_0_0j0
  · exact n12399_0_0j1
  · exact n12399_0_0j2
  · exact n12399_0_0j3
  · exact n12399_0_0j4
  · exact n12399_0_0j5
  · exact n12399_0_0j6
  · exact n12399_0_0j7
  · exact n12399_0_0j8
  · exact n12399_0_0j9
  · exact n12399_0_0j10
private theorem n12400_0_0j0 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12400_0_0v (by simp) n12400_0_0t0
private theorem n12400_0_0j1 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12400_0_0v (by simp) n12400_0_0t1
private theorem n12400_0_0j2 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12400_0_0v (by simp) n12400_0_0t2
private theorem n12400_0_0j3 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12400_0_0v (by simp) n12400_0_0t3
private theorem n12400_0_0j5 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12400_0_0v (by simp) n12400_0_0t5
private theorem n12400_0_0j6 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12400_0_0v (fun _ => activeSpan141) n12400_0_0t6
private theorem n12400_0_0j7 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12400_0_0v (by simp) n12400_0_0t7
private theorem n12400_0_0j8 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12400_0_0v (by simp) n12400_0_0t8
private theorem n12400_0_0j9 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12400_0_0v (by simp) n12400_0_0t9
private theorem n12400_0_0j4 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12400_valid endpointValue12401_valid endpointPass12400_4
private theorem n12400_0_0j10 : SpanFeatureComponent (atomOwner ⟨12400,by decide⟩) 141 (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12400_valid endpointValue12401_valid endpointPass12400_10
theorem atomReplay12400 : Numerics.SpanFeatureBounds (atomOwner ⟨12400,by decide⟩) (atomSpan ⟨12400,by decide⟩) (atomLeft ⟨12400,by decide⟩) (atomRight ⟨12400,by decide⟩) := by
  have hs : atomSpan ⟨12400,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12400,by decide⟩ = (⟨1184867317,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12400,by decide⟩ = (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12400_0_0j0
  · exact n12400_0_0j1
  · exact n12400_0_0j2
  · exact n12400_0_0j3
  · exact n12400_0_0j4
  · exact n12400_0_0j5
  · exact n12400_0_0j6
  · exact n12400_0_0j7
  · exact n12400_0_0j8
  · exact n12400_0_0j9
  · exact n12400_0_0j10
private theorem n12401_0_0j0 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12401_0_0v (by simp) n12401_0_0t0
private theorem n12401_0_0j1 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12401_0_0v (by simp) n12401_0_0t1
private theorem n12401_0_0j2 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12401_0_0v (by simp) n12401_0_0t2
private theorem n12401_0_0j3 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12401_0_0v (by simp) n12401_0_0t3
private theorem n12401_0_0j5 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12401_0_0v (by simp) n12401_0_0t5
private theorem n12401_0_0j6 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12401_0_0v (fun _ => activeSpan141) n12401_0_0t6
private theorem n12401_0_0j7 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12401_0_0v (by simp) n12401_0_0t7
private theorem n12401_0_0j8 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12401_0_0v (by simp) n12401_0_0t8
private theorem n12401_0_0j9 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12401_0_0v (by simp) n12401_0_0t9
private theorem n12401_0_0j4 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12401_valid endpointValue12402_valid endpointPass12401_4
private theorem n12401_0_0j10 : SpanFeatureComponent (atomOwner ⟨12401,by decide⟩) 141 (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12401_valid endpointValue12402_valid endpointPass12401_10
theorem atomReplay12401 : Numerics.SpanFeatureBounds (atomOwner ⟨12401,by decide⟩) (atomSpan ⟨12401,by decide⟩) (atomLeft ⟨12401,by decide⟩) (atomRight ⟨12401,by decide⟩) := by
  have hs : atomSpan ⟨12401,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12401,by decide⟩ = (⟨3998975707,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12401,by decide⟩ = (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12401_0_0j0
  · exact n12401_0_0j1
  · exact n12401_0_0j2
  · exact n12401_0_0j3
  · exact n12401_0_0j4
  · exact n12401_0_0j5
  · exact n12401_0_0j6
  · exact n12401_0_0j7
  · exact n12401_0_0j8
  · exact n12401_0_0j9
  · exact n12401_0_0j10
private theorem n12402_0_0j0 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12402_0_0v (by simp) n12402_0_0t0
private theorem n12402_0_0j1 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12402_0_0v (by simp) n12402_0_0t1
private theorem n12402_0_0j2 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12402_0_0v (by simp) n12402_0_0t2
private theorem n12402_0_0j3 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12402_0_0v (by simp) n12402_0_0t3
private theorem n12402_0_0j5 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12402_0_0v (by simp) n12402_0_0t5
private theorem n12402_0_0j6 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12402_0_0v (fun _ => activeSpan141) n12402_0_0t6
private theorem n12402_0_0j7 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12402_0_0v (by simp) n12402_0_0t7
private theorem n12402_0_0j8 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12402_0_0v (by simp) n12402_0_0t8
private theorem n12402_0_0j9 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12402_0_0v (by simp) n12402_0_0t9
private theorem n12402_0_0j4 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12402_valid endpointValue12403_valid endpointPass12402_4
private theorem n12402_0_0j10 : SpanFeatureComponent (atomOwner ⟨12402,by decide⟩) 141 (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) (⟨18514227,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12402_valid endpointValue12403_valid endpointPass12402_10
theorem atomReplay12402 : Numerics.SpanFeatureBounds (atomOwner ⟨12402,by decide⟩) (atomSpan ⟨12402,by decide⟩) (atomLeft ⟨12402,by decide⟩) (atomRight ⟨12402,by decide⟩) := by
  have hs : atomSpan ⟨12402,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12402,by decide⟩ = (⟨31992194557,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12402,by decide⟩ = (⟨18514227,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12402_0_0j0
  · exact n12402_0_0j1
  · exact n12402_0_0j2
  · exact n12402_0_0j3
  · exact n12402_0_0j4
  · exact n12402_0_0j5
  · exact n12402_0_0j6
  · exact n12402_0_0j7
  · exact n12402_0_0j8
  · exact n12402_0_0j9
  · exact n12402_0_0j10
private theorem n12403_0_0j0 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12403_0_0v (by simp) n12403_0_0t0
private theorem n12403_0_0j1 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12403_0_0v (by simp) n12403_0_0t1
private theorem n12403_0_0j2 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12403_0_0v (by simp) n12403_0_0t2
private theorem n12403_0_0j3 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12403_0_0v (by simp) n12403_0_0t3
private theorem n12403_0_0j5 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12403_0_0v (by simp) n12403_0_0t5
private theorem n12403_0_0j6 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12403_0_0v (fun _ => activeSpan141) n12403_0_0t6
private theorem n12403_0_0j7 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12403_0_0v (by simp) n12403_0_0t7
private theorem n12403_0_0j8 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12403_0_0v (by simp) n12403_0_0t8
private theorem n12403_0_0j9 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12403_0_0v (by simp) n12403_0_0t9
private theorem n12403_0_0j4 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12403_valid endpointValue12404_valid endpointPass12403_4
private theorem n12403_0_0j10 : SpanFeatureComponent (atomOwner ⟨12403,by decide⟩) 141 (⟨18514227,26214400,by decide,by decide⟩ : ℚ) (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12403_valid endpointValue12404_valid endpointPass12403_10
theorem atomReplay12403 : Numerics.SpanFeatureBounds (atomOwner ⟨12403,by decide⟩) (atomSpan ⟨12403,by decide⟩) (atomLeft ⟨12403,by decide⟩) (atomRight ⟨12403,by decide⟩) := by
  have hs : atomSpan ⟨12403,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12403,by decide⟩ = (⟨18514227,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12403,by decide⟩ = (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12403_0_0j0
  · exact n12403_0_0j1
  · exact n12403_0_0j2
  · exact n12403_0_0j3
  · exact n12403_0_0j4
  · exact n12403_0_0j5
  · exact n12403_0_0j6
  · exact n12403_0_0j7
  · exact n12403_0_0j8
  · exact n12403_0_0j9
  · exact n12403_0_0j10
private theorem n12404_0_0j0 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12404_0_0v (by simp) n12404_0_0t0
private theorem n12404_0_0j1 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12404_0_0v (by simp) n12404_0_0t1
private theorem n12404_0_0j2 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12404_0_0v (by simp) n12404_0_0t2
private theorem n12404_0_0j3 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12404_0_0v (by simp) n12404_0_0t3
private theorem n12404_0_0j5 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12404_0_0v (by simp) n12404_0_0t5
private theorem n12404_0_0j6 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12404_0_0v (fun _ => activeSpan141) n12404_0_0t6
private theorem n12404_0_0j7 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12404_0_0v (by simp) n12404_0_0t7
private theorem n12404_0_0j8 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12404_0_0v (by simp) n12404_0_0t8
private theorem n12404_0_0j9 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12404_0_0v (by simp) n12404_0_0t9
private theorem n12404_0_0j4 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12404_valid endpointValue12405_valid endpointPass12404_4
private theorem n12404_0_0j10 : SpanFeatureComponent (atomOwner ⟨12404,by decide⟩) 141 (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12404_valid endpointValue12405_valid endpointPass12404_10
theorem atomReplay12404 : Numerics.SpanFeatureBounds (atomOwner ⟨12404,by decide⟩) (atomSpan ⟨12404,by decide⟩) (atomLeft ⟨12404,by decide⟩) (atomRight ⟨12404,by decide⟩) := by
  have hs : atomSpan ⟨12404,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12404,by decide⟩ = (⟨31992974747,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12404,by decide⟩ = (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12404_0_0j0
  · exact n12404_0_0j1
  · exact n12404_0_0j2
  · exact n12404_0_0j3
  · exact n12404_0_0j4
  · exact n12404_0_0j5
  · exact n12404_0_0j6
  · exact n12404_0_0j7
  · exact n12404_0_0j8
  · exact n12404_0_0j9
  · exact n12404_0_0j10
private theorem n12405_0_0j0 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12405_0_0v (by simp) n12405_0_0t0
private theorem n12405_0_0j1 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12405_0_0v (by simp) n12405_0_0t1
private theorem n12405_0_0j2 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12405_0_0v (by simp) n12405_0_0t2
private theorem n12405_0_0j3 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12405_0_0v (by simp) n12405_0_0t3
private theorem n12405_0_0j5 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12405_0_0v (by simp) n12405_0_0t5
private theorem n12405_0_0j6 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12405_0_0v (fun _ => activeSpan141) n12405_0_0t6
private theorem n12405_0_0j7 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12405_0_0v (by simp) n12405_0_0t7
private theorem n12405_0_0j8 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12405_0_0v (by simp) n12405_0_0t8
private theorem n12405_0_0j9 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12405_0_0v (by simp) n12405_0_0t9
private theorem n12405_0_0j4 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12405_valid endpointValue12406_valid endpointPass12405_4
private theorem n12405_0_0j10 : SpanFeatureComponent (atomOwner ⟨12405,by decide⟩) 141 (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12405_valid endpointValue12406_valid endpointPass12405_10
theorem atomReplay12405 : Numerics.SpanFeatureBounds (atomOwner ⟨12405,by decide⟩) (atomSpan ⟨12405,by decide⟩) (atomLeft ⟨12405,by decide⟩) (atomRight ⟨12405,by decide⟩) := by
  have hs : atomSpan ⟨12405,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12405,by decide⟩ = (⟨3999170753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12405,by decide⟩ = (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12405_0_0j0
  · exact n12405_0_0j1
  · exact n12405_0_0j2
  · exact n12405_0_0j3
  · exact n12405_0_0j4
  · exact n12405_0_0j5
  · exact n12405_0_0j6
  · exact n12405_0_0j7
  · exact n12405_0_0j8
  · exact n12405_0_0j9
  · exact n12405_0_0j10
private theorem n12406_0_0j0 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12406_0_0v (by simp) n12406_0_0t0
private theorem n12406_0_0j1 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12406_0_0v (by simp) n12406_0_0t1
private theorem n12406_0_0j2 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12406_0_0v (by simp) n12406_0_0t2
private theorem n12406_0_0j3 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12406_0_0v (by simp) n12406_0_0t3
private theorem n12406_0_0j5 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12406_0_0v (by simp) n12406_0_0t5
private theorem n12406_0_0j6 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12406_0_0v (fun _ => activeSpan141) n12406_0_0t6
private theorem n12406_0_0j7 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12406_0_0v (by simp) n12406_0_0t7
private theorem n12406_0_0j8 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12406_0_0v (by simp) n12406_0_0t8
private theorem n12406_0_0j9 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12406_0_0v (by simp) n12406_0_0t9
private theorem n12406_0_0j4 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12406_valid endpointValue12407_valid endpointPass12406_4
private theorem n12406_0_0j10 : SpanFeatureComponent (atomOwner ⟨12406,by decide⟩) 141 (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) (⟨1907,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12406_valid endpointValue12407_valid endpointPass12406_10
theorem atomReplay12406 : Numerics.SpanFeatureBounds (atomOwner ⟨12406,by decide⟩) (atomSpan ⟨12406,by decide⟩) (atomLeft ⟨12406,by decide⟩) (atomRight ⟨12406,by decide⟩) := by
  have hs : atomSpan ⟨12406,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12406,by decide⟩ = (⟨1184954003,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12406,by decide⟩ = (⟨1907,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12406_0_0j0
  · exact n12406_0_0j1
  · exact n12406_0_0j2
  · exact n12406_0_0j3
  · exact n12406_0_0j4
  · exact n12406_0_0j5
  · exact n12406_0_0j6
  · exact n12406_0_0j7
  · exact n12406_0_0j8
  · exact n12406_0_0j9
  · exact n12406_0_0j10
private theorem n12407_0_0j0 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12407_0_0v (by simp) n12407_0_0t0
private theorem n12407_0_0j1 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12407_0_0v (by simp) n12407_0_0t1
private theorem n12407_0_0j2 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12407_0_0v (by simp) n12407_0_0t2
private theorem n12407_0_0j3 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12407_0_0v (by simp) n12407_0_0t3
private theorem n12407_0_0j5 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12407_0_0v (by simp) n12407_0_0t5
private theorem n12407_0_0j6 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12407_0_0v (fun _ => activeSpan141) n12407_0_0t6
private theorem n12407_0_0j7 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12407_0_0v (by simp) n12407_0_0t7
private theorem n12407_0_0j8 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12407_0_0v (by simp) n12407_0_0t8
private theorem n12407_0_0j9 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12407_0_0v (by simp) n12407_0_0t9
private theorem n12407_0_0j4 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12407_valid endpointValue12408_valid endpointPass12407_4
private theorem n12407_0_0j10 : SpanFeatureComponent (atomOwner ⟨12407,by decide⟩) 141 (⟨1907,2700,by decide,by decide⟩ : ℚ) (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12407_valid endpointValue12408_valid endpointPass12407_10
theorem atomReplay12407 : Numerics.SpanFeatureBounds (atomOwner ⟨12407,by decide⟩) (atomSpan ⟨12407,by decide⟩) (atomLeft ⟨12407,by decide⟩) (atomRight ⟨12407,by decide⟩) := by
  have hs : atomSpan ⟨12407,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12407,by decide⟩ = (⟨1907,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12407,by decide⟩ = (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12407_0_0j0
  · exact n12407_0_0j1
  · exact n12407_0_0j2
  · exact n12407_0_0j3
  · exact n12407_0_0j4
  · exact n12407_0_0j5
  · exact n12407_0_0j6
  · exact n12407_0_0j7
  · exact n12407_0_0j8
  · exact n12407_0_0j9
  · exact n12407_0_0j10
private theorem n12408_0_0j0 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12408_0_0v (by simp) n12408_0_0t0
private theorem n12408_0_0j1 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12408_0_0v (by simp) n12408_0_0t1
private theorem n12408_0_0j2 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12408_0_0v (by simp) n12408_0_0t2
private theorem n12408_0_0j3 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12408_0_0v (by simp) n12408_0_0t3
private theorem n12408_0_0j5 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12408_0_0v (by simp) n12408_0_0t5
private theorem n12408_0_0j6 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12408_0_0v (fun _ => activeSpan141) n12408_0_0t6
private theorem n12408_0_0j7 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12408_0_0v (by simp) n12408_0_0t7
private theorem n12408_0_0j8 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12408_0_0v (by simp) n12408_0_0t8
private theorem n12408_0_0j9 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12408_0_0v (by simp) n12408_0_0t9
private theorem n12408_0_0j4 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12408_valid endpointValue12409_valid endpointPass12408_4
private theorem n12408_0_0j10 : SpanFeatureComponent (atomOwner ⟨12408,by decide⟩) 141 (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) (⟨148124717,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12408_valid endpointValue12409_valid endpointPass12408_10
theorem atomReplay12408 : Numerics.SpanFeatureBounds (atomOwner ⟨12408,by decide⟩) (atomSpan ⟨12408,by decide⟩) (atomLeft ⟨12408,by decide⟩) (atomRight ⟨12408,by decide⟩) := by
  have hs : atomSpan ⟨12408,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12408,by decide⟩ = (⟨31994544511,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12408,by decide⟩ = (⟨148124717,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12408_0_0j0
  · exact n12408_0_0j1
  · exact n12408_0_0j2
  · exact n12408_0_0j3
  · exact n12408_0_0j4
  · exact n12408_0_0j5
  · exact n12408_0_0j6
  · exact n12408_0_0j7
  · exact n12408_0_0j8
  · exact n12408_0_0j9
  · exact n12408_0_0j10
private theorem n12409_0_0j0 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12409_0_0v (by simp) n12409_0_0t0
private theorem n12409_0_0j1 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12409_0_0v (by simp) n12409_0_0t1
private theorem n12409_0_0j2 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12409_0_0v (by simp) n12409_0_0t2
private theorem n12409_0_0j3 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12409_0_0v (by simp) n12409_0_0t3
private theorem n12409_0_0j5 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12409_0_0v (by simp) n12409_0_0t5
private theorem n12409_0_0j6 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12409_0_0v (fun _ => activeSpan141) n12409_0_0t6
private theorem n12409_0_0j7 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12409_0_0v (by simp) n12409_0_0t7
private theorem n12409_0_0j8 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12409_0_0v (by simp) n12409_0_0t8
private theorem n12409_0_0j9 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12409_0_0v (by simp) n12409_0_0t9
private theorem n12409_0_0j4 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12409_valid endpointValue12410_valid endpointPass12409_4
private theorem n12409_0_0j10 : SpanFeatureComponent (atomOwner ⟨12409,by decide⟩) 141 (⟨148124717,209715200,by decide,by decide⟩ : ℚ) (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12409_valid endpointValue12410_valid endpointPass12409_10
theorem atomReplay12409 : Numerics.SpanFeatureBounds (atomOwner ⟨12409,by decide⟩) (atomSpan ⟨12409,by decide⟩) (atomLeft ⟨12409,by decide⟩) (atomRight ⟨12409,by decide⟩) := by
  have hs : atomSpan ⟨12409,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12409,by decide⟩ = (⟨148124717,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12409,by decide⟩ = (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12409_0_0j0
  · exact n12409_0_0j1
  · exact n12409_0_0j2
  · exact n12409_0_0j3
  · exact n12409_0_0j4
  · exact n12409_0_0j5
  · exact n12409_0_0j6
  · exact n12409_0_0j7
  · exact n12409_0_0j8
  · exact n12409_0_0j9
  · exact n12409_0_0j10
private theorem n12410_0_0j0 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12410_0_0v (by simp) n12410_0_0t0
private theorem n12410_0_0j1 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12410_0_0v (by simp) n12410_0_0t1
private theorem n12410_0_0j2 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12410_0_0v (by simp) n12410_0_0t2
private theorem n12410_0_0j3 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12410_0_0v (by simp) n12410_0_0t3
private theorem n12410_0_0j5 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12410_0_0v (by simp) n12410_0_0t5
private theorem n12410_0_0j6 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12410_0_0v (fun _ => activeSpan141) n12410_0_0t6
private theorem n12410_0_0j7 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12410_0_0v (by simp) n12410_0_0t7
private theorem n12410_0_0j8 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12410_0_0v (by simp) n12410_0_0t8
private theorem n12410_0_0j9 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12410_0_0v (by simp) n12410_0_0t9
private theorem n12410_0_0j4 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12410_valid endpointValue12411_valid endpointPass12410_4
private theorem n12410_0_0j10 : SpanFeatureComponent (atomOwner ⟨12410,by decide⟩) 141 (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) (⟨499933279,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12410_valid endpointValue12411_valid endpointPass12410_10
theorem atomReplay12410 : Numerics.SpanFeatureBounds (atomOwner ⟨12410,by decide⟩) (atomSpan ⟨12410,by decide⟩) (atomLeft ⟨12410,by decide⟩) (atomRight ⟨12410,by decide⟩) := by
  have hs : atomSpan ⟨12410,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12410,by decide⟩ = (⟨31995333989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12410,by decide⟩ = (⟨499933279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12410_0_0j0
  · exact n12410_0_0j1
  · exact n12410_0_0j2
  · exact n12410_0_0j3
  · exact n12410_0_0j4
  · exact n12410_0_0j5
  · exact n12410_0_0j6
  · exact n12410_0_0j7
  · exact n12410_0_0j8
  · exact n12410_0_0j9
  · exact n12410_0_0j10
private theorem n12411_0_0j0 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12411_0_0v (by simp) n12411_0_0t0
private theorem n12411_0_0j1 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12411_0_0v (by simp) n12411_0_0t1
private theorem n12411_0_0j2 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12411_0_0v (by simp) n12411_0_0t2
private theorem n12411_0_0j3 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12411_0_0v (by simp) n12411_0_0t3
private theorem n12411_0_0j5 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12411_0_0v (by simp) n12411_0_0t5
private theorem n12411_0_0j6 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12411_0_0v (fun _ => activeSpan141) n12411_0_0t6
private theorem n12411_0_0j7 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12411_0_0v (by simp) n12411_0_0t7
private theorem n12411_0_0j8 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12411_0_0v (by simp) n12411_0_0t8
private theorem n12411_0_0j9 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12411_0_0v (by simp) n12411_0_0t9
private theorem n12411_0_0j4 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12411_valid endpointValue12412_valid endpointPass12411_4
private theorem n12411_0_0j10 : SpanFeatureComponent (atomOwner ⟨12411,by decide⟩) 141 (⟨499933279,707788800,by decide,by decide⟩ : ℚ) (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12411_valid endpointValue12412_valid endpointPass12411_10
theorem atomReplay12411 : Numerics.SpanFeatureBounds (atomOwner ⟨12411,by decide⟩) (atomSpan ⟨12411,by decide⟩) (atomLeft ⟨12411,by decide⟩) (atomRight ⟨12411,by decide⟩) := by
  have hs : atomSpan ⟨12411,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12411,by decide⟩ = (⟨499933279,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12411,by decide⟩ = (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12411_0_0j0
  · exact n12411_0_0j1
  · exact n12411_0_0j2
  · exact n12411_0_0j3
  · exact n12411_0_0j4
  · exact n12411_0_0j5
  · exact n12411_0_0j6
  · exact n12411_0_0j7
  · exact n12411_0_0j8
  · exact n12411_0_0j9
  · exact n12411_0_0j10
private theorem n12412_0_0j0 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12412_0_0v (by simp) n12412_0_0t0
private theorem n12412_0_0j1 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12412_0_0v (by simp) n12412_0_0t1
private theorem n12412_0_0j2 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12412_0_0v (by simp) n12412_0_0t2
private theorem n12412_0_0j3 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12412_0_0v (by simp) n12412_0_0t3
private theorem n12412_0_0j5 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12412_0_0v (by simp) n12412_0_0t5
private theorem n12412_0_0j6 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12412_0_0v (fun _ => activeSpan141) n12412_0_0t6
private theorem n12412_0_0j7 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12412_0_0v (by simp) n12412_0_0t7
private theorem n12412_0_0j8 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12412_0_0v (by simp) n12412_0_0t8
private theorem n12412_0_0j9 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12412_0_0v (by simp) n12412_0_0t9
private theorem n12412_0_0j4 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12412_valid endpointValue12413_valid endpointPass12412_4
private theorem n12412_0_0j10 : SpanFeatureComponent (atomOwner ⟨12412,by decide⟩) 141 (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12412_valid endpointValue12413_valid endpointPass12412_10
theorem atomReplay12412 : Numerics.SpanFeatureBounds (atomOwner ⟨12412,by decide⟩) (atomSpan ⟨12412,by decide⟩) (atomLeft ⟨12412,by decide⟩) (atomRight ⟨12412,by decide⟩) := by
  have hs : atomSpan ⟨12412,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12412,by decide⟩ = (⟨1185041721,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12412,by decide⟩ = (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12412_0_0j0
  · exact n12412_0_0j1
  · exact n12412_0_0j2
  · exact n12412_0_0j3
  · exact n12412_0_0j4
  · exact n12412_0_0j5
  · exact n12412_0_0j6
  · exact n12412_0_0j7
  · exact n12412_0_0j8
  · exact n12412_0_0j9
  · exact n12412_0_0j10
private theorem n12413_0_0j0 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12413_0_0v (by simp) n12413_0_0t0
private theorem n12413_0_0j1 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12413_0_0v (by simp) n12413_0_0t1
private theorem n12413_0_0j2 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12413_0_0v (by simp) n12413_0_0t2
private theorem n12413_0_0j3 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12413_0_0v (by simp) n12413_0_0t3
private theorem n12413_0_0j5 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12413_0_0v (by simp) n12413_0_0t5
private theorem n12413_0_0j6 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12413_0_0v (fun _ => activeSpan141) n12413_0_0t6
private theorem n12413_0_0j7 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12413_0_0v (by simp) n12413_0_0t7
private theorem n12413_0_0j8 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12413_0_0v (by simp) n12413_0_0t8
private theorem n12413_0_0j9 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12413_0_0v (by simp) n12413_0_0t9
private theorem n12413_0_0j4 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12413_valid endpointValue12414_valid endpointPass12413_4
private theorem n12413_0_0j10 : SpanFeatureComponent (atomOwner ⟨12413,by decide⟩) 141 (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12413_valid endpointValue12414_valid endpointPass12413_10
theorem atomReplay12413 : Numerics.SpanFeatureBounds (atomOwner ⟨12413,by decide⟩) (atomSpan ⟨12413,by decide⟩) (atomLeft ⟨12413,by decide⟩) (atomRight ⟨12413,by decide⟩) := by
  have hs : atomSpan ⟨12413,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12413,by decide⟩ = (⟨3999565477,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12413,by decide⟩ = (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12413_0_0j0
  · exact n12413_0_0j1
  · exact n12413_0_0j2
  · exact n12413_0_0j3
  · exact n12413_0_0j4
  · exact n12413_0_0j5
  · exact n12413_0_0j6
  · exact n12413_0_0j7
  · exact n12413_0_0j8
  · exact n12413_0_0j9
  · exact n12413_0_0j10
private theorem n12414_0_0j0 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12414_0_0v (by simp) n12414_0_0t0
private theorem n12414_0_0j1 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12414_0_0v (by simp) n12414_0_0t1
private theorem n12414_0_0j2 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12414_0_0v (by simp) n12414_0_0t2
private theorem n12414_0_0j3 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12414_0_0v (by simp) n12414_0_0t3
private theorem n12414_0_0j5 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12414_0_0v (by simp) n12414_0_0t5
private theorem n12414_0_0j6 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12414_0_0v (fun _ => activeSpan141) n12414_0_0t6
private theorem n12414_0_0j7 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12414_0_0v (by simp) n12414_0_0t7
private theorem n12414_0_0j8 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12414_0_0v (by simp) n12414_0_0t8
private theorem n12414_0_0j9 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12414_0_0v (by simp) n12414_0_0t9
private theorem n12414_0_0j4 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12414_valid endpointValue12415_valid endpointPass12414_4
private theorem n12414_0_0j10 : SpanFeatureComponent (atomOwner ⟨12414,by decide⟩) 141 (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) (⟨2314621,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12414_valid endpointValue12415_valid endpointPass12414_10
theorem atomReplay12414 : Numerics.SpanFeatureBounds (atomOwner ⟨12414,by decide⟩) (atomSpan ⟨12414,by decide⟩) (atomLeft ⟨12414,by decide⟩) (atomRight ⟨12414,by decide⟩) := by
  have hs : atomSpan ⟨12414,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12414,by decide⟩ = (⟨31996921897,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12414,by decide⟩ = (⟨2314621,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12414_0_0j0
  · exact n12414_0_0j1
  · exact n12414_0_0j2
  · exact n12414_0_0j3
  · exact n12414_0_0j4
  · exact n12414_0_0j5
  · exact n12414_0_0j6
  · exact n12414_0_0j7
  · exact n12414_0_0j8
  · exact n12414_0_0j9
  · exact n12414_0_0j10
private theorem n12415_0_0j0 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12415_0_0v (by simp) n12415_0_0t0
private theorem n12415_0_0j1 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12415_0_0v (by simp) n12415_0_0t1
private theorem n12415_0_0j2 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12415_0_0v (by simp) n12415_0_0t2
private theorem n12415_0_0j3 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12415_0_0v (by simp) n12415_0_0t3
private theorem n12415_0_0j5 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12415_0_0v (by simp) n12415_0_0t5
private theorem n12415_0_0j6 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12415_0_0v (fun _ => activeSpan141) n12415_0_0t6
private theorem n12415_0_0j7 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12415_0_0v (by simp) n12415_0_0t7
private theorem n12415_0_0j8 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12415_0_0v (by simp) n12415_0_0t8
private theorem n12415_0_0j9 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12415_0_0v (by simp) n12415_0_0t9
private theorem n12415_0_0j4 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12415_valid endpointValue12416_valid endpointPass12415_4
private theorem n12415_0_0j10 : SpanFeatureComponent (atomOwner ⟨12415,by decide⟩) 141 (⟨2314621,3276800,by decide,by decide⟩ : ℚ) (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12415_valid endpointValue12416_valid endpointPass12415_10
theorem atomReplay12415 : Numerics.SpanFeatureBounds (atomOwner ⟨12415,by decide⟩) (atomSpan ⟨12415,by decide⟩) (atomLeft ⟨12415,by decide⟩) (atomRight ⟨12415,by decide⟩) := by
  have hs : atomSpan ⟨12415,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12415,by decide⟩ = (⟨2314621,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12415,by decide⟩ = (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12415_0_0j0
  · exact n12415_0_0j1
  · exact n12415_0_0j2
  · exact n12415_0_0j3
  · exact n12415_0_0j4
  · exact n12415_0_0j5
  · exact n12415_0_0j6
  · exact n12415_0_0j7
  · exact n12415_0_0j8
  · exact n12415_0_0j9
  · exact n12415_0_0j10

theorem replayPart387 : CoversIndices AtomReplayed 12384 12416 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12384 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12384
  · intro h
    exact atomReplay12385
  · intro h
    exact atomReplay12386
  · intro h
    exact atomReplay12387
  · intro h
    exact atomReplay12388
  · intro h
    exact atomReplay12389
  · intro h
    exact atomReplay12390
  · intro h
    exact atomReplay12391
  · intro h
    exact atomReplay12392
  · intro h
    exact atomReplay12393
  · intro h
    exact atomReplay12394
  · intro h
    exact atomReplay12395
  · intro h
    exact atomReplay12396
  · intro h
    exact atomReplay12397
  · intro h
    exact atomReplay12398
  · intro h
    exact atomReplay12399
  · intro h
    exact atomReplay12400
  · intro h
    exact atomReplay12401
  · intro h
    exact atomReplay12402
  · intro h
    exact atomReplay12403
  · intro h
    exact atomReplay12404
  · intro h
    exact atomReplay12405
  · intro h
    exact atomReplay12406
  · intro h
    exact atomReplay12407
  · intro h
    exact atomReplay12408
  · intro h
    exact atomReplay12409
  · intro h
    exact atomReplay12410
  · intro h
    exact atomReplay12411
  · intro h
    exact atomReplay12412
  · intro h
    exact atomReplay12413
  · intro h
    exact atomReplay12414
  · intro h
    exact atomReplay12415
end Frankl.CertificateFeature
