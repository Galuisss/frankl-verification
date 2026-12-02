import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part402
import Frankl.CertificateFeatureReplay.Part400
import Frankl.CertificateActiveSets.Part036
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part039
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12864_0_0j0 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12864_0_0v (by simp) n12864_0_0t0
private theorem n12864_0_0j1 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12864_0_0v (by simp) n12864_0_0t1
private theorem n12864_0_0j2 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12864_0_0v (by simp) n12864_0_0t2
private theorem n12864_0_0j3 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12864_0_0v (by simp) n12864_0_0t3
private theorem n12864_0_0j5 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12864_0_0v (by simp) n12864_0_0t5
private theorem n12864_0_0j6 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12864_0_0v (fun _ => activeSpan144) n12864_0_0t6
private theorem n12864_0_0j7 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12864_0_0v (by simp) n12864_0_0t7
private theorem n12864_0_0j8 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12864_0_0v (by simp) n12864_0_0t8
private theorem n12864_0_0j9 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12864_0_0v (by simp) n12864_0_0t9
private theorem n12864_0_0j4 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12864_valid endpointValue12865_valid endpointPass12864_4
private theorem n12864_0_0j10 : SpanFeatureComponent (atomOwner ⟨12864,by decide⟩) 144 (⟨511239293,707788800,by decide,by decide⟩ : ℚ) (⟨1597709,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12864_valid endpointValue12865_valid endpointPass12864_10
theorem atomReplay12864 : Numerics.SpanFeatureBounds (atomOwner ⟨12864,by decide⟩) (atomSpan ⟨12864,by decide⟩) (atomLeft ⟨12864,by decide⟩) (atomRight ⟨12864,by decide⟩) := by
  have hs : atomSpan ⟨12864,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12864,by decide⟩ = (⟨511239293,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12864,by decide⟩ = (⟨1597709,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12864_0_0j0
  · exact n12864_0_0j1
  · exact n12864_0_0j2
  · exact n12864_0_0j3
  · exact n12864_0_0j4
  · exact n12864_0_0j5
  · exact n12864_0_0j6
  · exact n12864_0_0j7
  · exact n12864_0_0j8
  · exact n12864_0_0j9
  · exact n12864_0_0j10
private theorem n12865_0_0j0 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12865_0_0v (by simp) n12865_0_0t0
private theorem n12865_0_0j1 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12865_0_0v (by simp) n12865_0_0t1
private theorem n12865_0_0j2 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12865_0_0v (by simp) n12865_0_0t2
private theorem n12865_0_0j3 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12865_0_0v (by simp) n12865_0_0t3
private theorem n12865_0_0j5 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12865_0_0v (by simp) n12865_0_0t5
private theorem n12865_0_0j6 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12865_0_0v (fun _ => activeSpan144) n12865_0_0t6
private theorem n12865_0_0j7 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12865_0_0v (by simp) n12865_0_0t7
private theorem n12865_0_0j8 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12865_0_0v (by simp) n12865_0_0t8
private theorem n12865_0_0j9 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12865_0_0v (by simp) n12865_0_0t9
private theorem n12865_0_0j4 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12865_valid endpointValue12866_valid endpointPass12865_4
private theorem n12865_0_0j10 : SpanFeatureComponent (atomOwner ⟨12865,by decide⟩) 144 (⟨1597709,2211840,by decide,by decide⟩ : ℚ) (⟨18936833,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12865_valid endpointValue12866_valid endpointPass12865_10
theorem atomReplay12865 : Numerics.SpanFeatureBounds (atomOwner ⟨12865,by decide⟩) (atomSpan ⟨12865,by decide⟩) (atomLeft ⟨12865,by decide⟩) (atomRight ⟨12865,by decide⟩) := by
  have hs : atomSpan ⟨12865,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12865,by decide⟩ = (⟨1597709,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12865,by decide⟩ = (⟨18936833,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12865_0_0j0
  · exact n12865_0_0j1
  · exact n12865_0_0j2
  · exact n12865_0_0j3
  · exact n12865_0_0j4
  · exact n12865_0_0j5
  · exact n12865_0_0j6
  · exact n12865_0_0j7
  · exact n12865_0_0j8
  · exact n12865_0_0j9
  · exact n12865_0_0j10
private theorem n12866_0_0j0 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12866_0_0v (by simp) n12866_0_0t0
private theorem n12866_0_0j1 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12866_0_0v (by simp) n12866_0_0t1
private theorem n12866_0_0j2 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12866_0_0v (by simp) n12866_0_0t2
private theorem n12866_0_0j3 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12866_0_0v (by simp) n12866_0_0t3
private theorem n12866_0_0j5 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12866_0_0v (by simp) n12866_0_0t5
private theorem n12866_0_0j6 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12866_0_0v (fun _ => activeSpan144) n12866_0_0t6
private theorem n12866_0_0j7 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12866_0_0v (by simp) n12866_0_0t7
private theorem n12866_0_0j8 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12866_0_0v (by simp) n12866_0_0t8
private theorem n12866_0_0j9 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12866_0_0v (by simp) n12866_0_0t9
private theorem n12866_0_0j4 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12866_valid endpointValue12867_valid endpointPass12866_4
private theorem n12866_0_0j10 : SpanFeatureComponent (atomOwner ⟨12866,by decide⟩) 144 (⟨18936833,26214400,by decide,by decide⟩ : ℚ) (⟨12783053,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12866_valid endpointValue12867_valid endpointPass12866_10
theorem atomReplay12866 : Numerics.SpanFeatureBounds (atomOwner ⟨12866,by decide⟩) (atomSpan ⟨12866,by decide⟩) (atomLeft ⟨12866,by decide⟩) (atomRight ⟨12866,by decide⟩) := by
  have hs : atomSpan ⟨12866,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12866,by decide⟩ = (⟨18936833,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12866,by decide⟩ = (⟨12783053,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12866_0_0j0
  · exact n12866_0_0j1
  · exact n12866_0_0j2
  · exact n12866_0_0j3
  · exact n12866_0_0j4
  · exact n12866_0_0j5
  · exact n12866_0_0j6
  · exact n12866_0_0j7
  · exact n12866_0_0j8
  · exact n12866_0_0j9
  · exact n12866_0_0j10
private theorem n12867_0_0j0 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12867_0_0v (by simp) n12867_0_0t0
private theorem n12867_0_0j1 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12867_0_0v (by simp) n12867_0_0t1
private theorem n12867_0_0j2 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12867_0_0v (by simp) n12867_0_0t2
private theorem n12867_0_0j3 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12867_0_0v (by simp) n12867_0_0t3
private theorem n12867_0_0j5 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12867_0_0v (by simp) n12867_0_0t5
private theorem n12867_0_0j6 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12867_0_0v (fun _ => activeSpan144) n12867_0_0t6
private theorem n12867_0_0j7 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12867_0_0v (by simp) n12867_0_0t7
private theorem n12867_0_0j8 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12867_0_0v (by simp) n12867_0_0t8
private theorem n12867_0_0j9 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12867_0_0v (by simp) n12867_0_0t9
private theorem n12867_0_0j4 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12867_valid endpointValue12868_valid endpointPass12867_4
private theorem n12867_0_0j10 : SpanFeatureComponent (atomOwner ⟨12867,by decide⟩) 144 (⟨12783053,17694720,by decide,by decide⟩ : ℚ) (⟨511349761,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12867_valid endpointValue12868_valid endpointPass12867_10
theorem atomReplay12867 : Numerics.SpanFeatureBounds (atomOwner ⟨12867,by decide⟩) (atomSpan ⟨12867,by decide⟩) (atomLeft ⟨12867,by decide⟩) (atomRight ⟨12867,by decide⟩) := by
  have hs : atomSpan ⟨12867,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12867,by decide⟩ = (⟨12783053,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12867,by decide⟩ = (⟨511349761,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12867_0_0j0
  · exact n12867_0_0j1
  · exact n12867_0_0j2
  · exact n12867_0_0j3
  · exact n12867_0_0j4
  · exact n12867_0_0j5
  · exact n12867_0_0j6
  · exact n12867_0_0j7
  · exact n12867_0_0j8
  · exact n12867_0_0j9
  · exact n12867_0_0j10
private theorem n12868_0_0j0 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12868_0_0v (by simp) n12868_0_0t0
private theorem n12868_0_0j1 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12868_0_0v (by simp) n12868_0_0t1
private theorem n12868_0_0j2 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12868_0_0v (by simp) n12868_0_0t2
private theorem n12868_0_0j3 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12868_0_0v (by simp) n12868_0_0t3
private theorem n12868_0_0j5 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12868_0_0v (by simp) n12868_0_0t5
private theorem n12868_0_0j6 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12868_0_0v (fun _ => activeSpan144) n12868_0_0t6
private theorem n12868_0_0j7 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12868_0_0v (by simp) n12868_0_0t7
private theorem n12868_0_0j8 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12868_0_0v (by simp) n12868_0_0t8
private theorem n12868_0_0j9 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12868_0_0v (by simp) n12868_0_0t9
private theorem n12868_0_0j4 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12868_valid endpointValue12869_valid endpointPass12868_4
private theorem n12868_0_0j10 : SpanFeatureComponent (atomOwner ⟨12868,by decide⟩) 144 (⟨511349761,707788800,by decide,by decide⟩ : ℚ) (⟨289,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12868_valid endpointValue12869_valid endpointPass12868_10
theorem atomReplay12868 : Numerics.SpanFeatureBounds (atomOwner ⟨12868,by decide⟩) (atomSpan ⟨12868,by decide⟩) (atomLeft ⟨12868,by decide⟩) (atomRight ⟨12868,by decide⟩) := by
  have hs : atomSpan ⟨12868,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12868,by decide⟩ = (⟨511349761,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12868,by decide⟩ = (⟨289,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12868_0_0j0
  · exact n12868_0_0j1
  · exact n12868_0_0j2
  · exact n12868_0_0j3
  · exact n12868_0_0j4
  · exact n12868_0_0j5
  · exact n12868_0_0j6
  · exact n12868_0_0j7
  · exact n12868_0_0j8
  · exact n12868_0_0j9
  · exact n12868_0_0j10
private theorem n12869_0_0j0 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12869_0_0v (by simp) n12869_0_0t0
private theorem n12869_0_0j1 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12869_0_0v (by simp) n12869_0_0t1
private theorem n12869_0_0j2 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12869_0_0v (by simp) n12869_0_0t2
private theorem n12869_0_0j3 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12869_0_0v (by simp) n12869_0_0t3
private theorem n12869_0_0j5 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12869_0_0v (by simp) n12869_0_0t5
private theorem n12869_0_0j6 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12869_0_0v (fun _ => activeSpan144) n12869_0_0t6
private theorem n12869_0_0j7 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12869_0_0v (by simp) n12869_0_0t7
private theorem n12869_0_0j8 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12869_0_0v (by simp) n12869_0_0t8
private theorem n12869_0_0j9 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12869_0_0v (by simp) n12869_0_0t9
private theorem n12869_0_0j4 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12869_valid endpointValue12870_valid endpointPass12869_4
private theorem n12869_0_0j10 : SpanFeatureComponent (atomOwner ⟨12869,by decide⟩) 144 (⟨289,400,by decide,by decide⟩ : ℚ) (⟨102281011,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12869_valid endpointValue12870_valid endpointPass12869_10
theorem atomReplay12869 : Numerics.SpanFeatureBounds (atomOwner ⟨12869,by decide⟩) (atomSpan ⟨12869,by decide⟩) (atomLeft ⟨12869,by decide⟩) (atomRight ⟨12869,by decide⟩) := by
  have hs : atomSpan ⟨12869,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12869,by decide⟩ = (⟨289,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12869,by decide⟩ = (⟨102281011,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12869_0_0j0
  · exact n12869_0_0j1
  · exact n12869_0_0j2
  · exact n12869_0_0j3
  · exact n12869_0_0j4
  · exact n12869_0_0j5
  · exact n12869_0_0j6
  · exact n12869_0_0j7
  · exact n12869_0_0j8
  · exact n12869_0_0j9
  · exact n12869_0_0j10
private theorem n12870_0_0j0 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12870_0_0v (by simp) n12870_0_0t0
private theorem n12870_0_0j1 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12870_0_0v (by simp) n12870_0_0t1
private theorem n12870_0_0j2 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12870_0_0v (by simp) n12870_0_0t2
private theorem n12870_0_0j3 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12870_0_0v (by simp) n12870_0_0t3
private theorem n12870_0_0j5 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12870_0_0v (by simp) n12870_0_0t5
private theorem n12870_0_0j6 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12870_0_0v (fun _ => activeSpan144) n12870_0_0t6
private theorem n12870_0_0j7 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12870_0_0v (by simp) n12870_0_0t7
private theorem n12870_0_0j8 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12870_0_0v (by simp) n12870_0_0t8
private theorem n12870_0_0j9 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12870_0_0v (by simp) n12870_0_0t9
private theorem n12870_0_0j4 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12870_valid endpointValue12871_valid endpointPass12870_4
private theorem n12870_0_0j10 : SpanFeatureComponent (atomOwner ⟨12870,by decide⟩) 144 (⟨102281011,141557760,by decide,by decide⟩ : ℚ) (⟨63929087,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12870_valid endpointValue12871_valid endpointPass12870_10
theorem atomReplay12870 : Numerics.SpanFeatureBounds (atomOwner ⟨12870,by decide⟩) (atomSpan ⟨12870,by decide⟩) (atomLeft ⟨12870,by decide⟩) (atomRight ⟨12870,by decide⟩) := by
  have hs : atomSpan ⟨12870,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12870,by decide⟩ = (⟨102281011,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12870,by decide⟩ = (⟨63929087,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12870_0_0j0
  · exact n12870_0_0j1
  · exact n12870_0_0j2
  · exact n12870_0_0j3
  · exact n12870_0_0j4
  · exact n12870_0_0j5
  · exact n12870_0_0j6
  · exact n12870_0_0j7
  · exact n12870_0_0j8
  · exact n12870_0_0j9
  · exact n12870_0_0j10
private theorem n12871_0_0j0 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12871_0_0v (by simp) n12871_0_0t0
private theorem n12871_0_0j1 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12871_0_0v (by simp) n12871_0_0t1
private theorem n12871_0_0j2 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12871_0_0v (by simp) n12871_0_0t2
private theorem n12871_0_0j3 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12871_0_0v (by simp) n12871_0_0t3
private theorem n12871_0_0j5 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12871_0_0v (by simp) n12871_0_0t5
private theorem n12871_0_0j6 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12871_0_0v (fun _ => activeSpan144) n12871_0_0t6
private theorem n12871_0_0j7 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12871_0_0v (by simp) n12871_0_0t7
private theorem n12871_0_0j8 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12871_0_0v (by simp) n12871_0_0t8
private theorem n12871_0_0j9 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12871_0_0v (by simp) n12871_0_0t9
private theorem n12871_0_0j4 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12871_valid endpointValue12872_valid endpointPass12871_4
private theorem n12871_0_0j10 : SpanFeatureComponent (atomOwner ⟨12871,by decide⟩) 144 (⟨63929087,88473600,by decide,by decide⟩ : ℚ) (⟨757719,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12871_valid endpointValue12872_valid endpointPass12871_10
theorem atomReplay12871 : Numerics.SpanFeatureBounds (atomOwner ⟨12871,by decide⟩) (atomSpan ⟨12871,by decide⟩) (atomLeft ⟨12871,by decide⟩) (atomRight ⟨12871,by decide⟩) := by
  have hs : atomSpan ⟨12871,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12871,by decide⟩ = (⟨63929087,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12871,by decide⟩ = (⟨757719,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12871_0_0j0
  · exact n12871_0_0j1
  · exact n12871_0_0j2
  · exact n12871_0_0j3
  · exact n12871_0_0j4
  · exact n12871_0_0j5
  · exact n12871_0_0j6
  · exact n12871_0_0j7
  · exact n12871_0_0j8
  · exact n12871_0_0j9
  · exact n12871_0_0j10
private theorem n12872_0_0j0 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12872_0_0v (by simp) n12872_0_0t0
private theorem n12872_0_0j1 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12872_0_0v (by simp) n12872_0_0t1
private theorem n12872_0_0j2 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12872_0_0v (by simp) n12872_0_0t2
private theorem n12872_0_0j3 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12872_0_0v (by simp) n12872_0_0t3
private theorem n12872_0_0j5 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12872_0_0v (by simp) n12872_0_0t5
private theorem n12872_0_0j6 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12872_0_0v (fun _ => activeSpan144) n12872_0_0t6
private theorem n12872_0_0j7 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12872_0_0v (by simp) n12872_0_0t7
private theorem n12872_0_0j8 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12872_0_0v (by simp) n12872_0_0t8
private theorem n12872_0_0j9 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12872_0_0v (by simp) n12872_0_0t9
private theorem n12872_0_0j4 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12872_valid endpointValue12873_valid endpointPass12872_4
private theorem n12872_0_0j10 : SpanFeatureComponent (atomOwner ⟨12872,by decide⟩) 144 (⟨757719,1048576,by decide,by decide⟩ : ℚ) (⟨7991999,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12872_valid endpointValue12873_valid endpointPass12872_10
theorem atomReplay12872 : Numerics.SpanFeatureBounds (atomOwner ⟨12872,by decide⟩) (atomSpan ⟨12872,by decide⟩) (atomLeft ⟨12872,by decide⟩) (atomRight ⟨12872,by decide⟩) := by
  have hs : atomSpan ⟨12872,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12872,by decide⟩ = (⟨757719,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12872,by decide⟩ = (⟨7991999,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12872_0_0j0
  · exact n12872_0_0j1
  · exact n12872_0_0j2
  · exact n12872_0_0j3
  · exact n12872_0_0j4
  · exact n12872_0_0j5
  · exact n12872_0_0j6
  · exact n12872_0_0j7
  · exact n12872_0_0j8
  · exact n12872_0_0j9
  · exact n12872_0_0j10
private theorem n12873_0_0j0 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12873_0_0v (by simp) n12873_0_0t0
private theorem n12873_0_0j1 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12873_0_0v (by simp) n12873_0_0t1
private theorem n12873_0_0j2 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12873_0_0v (by simp) n12873_0_0t2
private theorem n12873_0_0j3 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12873_0_0v (by simp) n12873_0_0t3
private theorem n12873_0_0j5 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12873_0_0v (by simp) n12873_0_0t5
private theorem n12873_0_0j6 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12873_0_0v (fun _ => activeSpan144) n12873_0_0t6
private theorem n12873_0_0j7 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12873_0_0v (by simp) n12873_0_0t7
private theorem n12873_0_0j8 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12873_0_0v (by simp) n12873_0_0t8
private theorem n12873_0_0j9 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12873_0_0v (by simp) n12873_0_0t9
private theorem n12873_0_0j4 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12873_valid endpointValue12874_valid endpointPass12873_4
private theorem n12873_0_0j10 : SpanFeatureComponent (atomOwner ⟨12873,by decide⟩) 144 (⟨7991999,11059200,by decide,by decide⟩ : ℚ) (⟨511515523,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12873_valid endpointValue12874_valid endpointPass12873_10
theorem atomReplay12873 : Numerics.SpanFeatureBounds (atomOwner ⟨12873,by decide⟩) (atomSpan ⟨12873,by decide⟩) (atomLeft ⟨12873,by decide⟩) (atomRight ⟨12873,by decide⟩) := by
  have hs : atomSpan ⟨12873,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12873,by decide⟩ = (⟨7991999,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12873,by decide⟩ = (⟨511515523,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12873_0_0j0
  · exact n12873_0_0j1
  · exact n12873_0_0j2
  · exact n12873_0_0j3
  · exact n12873_0_0j4
  · exact n12873_0_0j5
  · exact n12873_0_0j6
  · exact n12873_0_0j7
  · exact n12873_0_0j8
  · exact n12873_0_0j9
  · exact n12873_0_0j10
private theorem n12874_0_0j0 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12874_0_0v (by simp) n12874_0_0t0
private theorem n12874_0_0j1 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12874_0_0v (by simp) n12874_0_0t1
private theorem n12874_0_0j2 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12874_0_0v (by simp) n12874_0_0t2
private theorem n12874_0_0j3 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12874_0_0v (by simp) n12874_0_0t3
private theorem n12874_0_0j5 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12874_0_0v (by simp) n12874_0_0t5
private theorem n12874_0_0j6 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12874_0_0v (fun _ => activeSpan144) n12874_0_0t6
private theorem n12874_0_0j7 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12874_0_0v (by simp) n12874_0_0t7
private theorem n12874_0_0j8 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12874_0_0v (by simp) n12874_0_0t8
private theorem n12874_0_0j9 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12874_0_0v (by simp) n12874_0_0t9
private theorem n12874_0_0j4 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12874_valid endpointValue12875_valid endpointPass12874_4
private theorem n12874_0_0j10 : SpanFeatureComponent (atomOwner ⟨12874,by decide⟩) 144 (⟨511515523,707788800,by decide,by decide⟩ : ℚ) (⟨473651,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12874_valid endpointValue12875_valid endpointPass12874_10
theorem atomReplay12874 : Numerics.SpanFeatureBounds (atomOwner ⟨12874,by decide⟩) (atomSpan ⟨12874,by decide⟩) (atomLeft ⟨12874,by decide⟩) (atomRight ⟨12874,by decide⟩) := by
  have hs : atomSpan ⟨12874,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12874,by decide⟩ = (⟨511515523,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12874,by decide⟩ = (⟨473651,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12874_0_0j0
  · exact n12874_0_0j1
  · exact n12874_0_0j2
  · exact n12874_0_0j3
  · exact n12874_0_0j4
  · exact n12874_0_0j5
  · exact n12874_0_0j6
  · exact n12874_0_0j7
  · exact n12874_0_0j8
  · exact n12874_0_0j9
  · exact n12874_0_0j10
private theorem n12875_0_0j0 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12875_0_0v (by simp) n12875_0_0t0
private theorem n12875_0_0j1 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12875_0_0v (by simp) n12875_0_0t1
private theorem n12875_0_0j2 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12875_0_0v (by simp) n12875_0_0t2
private theorem n12875_0_0j3 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12875_0_0v (by simp) n12875_0_0t3
private theorem n12875_0_0j5 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12875_0_0v (by simp) n12875_0_0t5
private theorem n12875_0_0j6 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12875_0_0v (fun _ => activeSpan144) n12875_0_0t6
private theorem n12875_0_0j7 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12875_0_0v (by simp) n12875_0_0t7
private theorem n12875_0_0j8 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12875_0_0v (by simp) n12875_0_0t8
private theorem n12875_0_0j9 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12875_0_0v (by simp) n12875_0_0t9
private theorem n12875_0_0j4 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12875_valid endpointValue12876_valid endpointPass12875_4
private theorem n12875_0_0j10 : SpanFeatureComponent (atomOwner ⟨12875,by decide⟩) 144 (⟨473651,655360,by decide,by decide⟩ : ℚ) (⟨511570601,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12875_valid endpointValue12876_valid endpointPass12875_10
theorem atomReplay12875 : Numerics.SpanFeatureBounds (atomOwner ⟨12875,by decide⟩) (atomSpan ⟨12875,by decide⟩) (atomLeft ⟨12875,by decide⟩) (atomRight ⟨12875,by decide⟩) := by
  have hs : atomSpan ⟨12875,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12875,by decide⟩ = (⟨473651,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12875,by decide⟩ = (⟨511570601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12875_0_0j0
  · exact n12875_0_0j1
  · exact n12875_0_0j2
  · exact n12875_0_0j3
  · exact n12875_0_0j4
  · exact n12875_0_0j5
  · exact n12875_0_0j6
  · exact n12875_0_0j7
  · exact n12875_0_0j8
  · exact n12875_0_0j9
  · exact n12875_0_0j10
private theorem n12876_0_0j0 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12876_0_0v (by simp) n12876_0_0t0
private theorem n12876_0_0j1 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12876_0_0v (by simp) n12876_0_0t1
private theorem n12876_0_0j2 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12876_0_0v (by simp) n12876_0_0t2
private theorem n12876_0_0j3 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12876_0_0v (by simp) n12876_0_0t3
private theorem n12876_0_0j5 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12876_0_0v (by simp) n12876_0_0t5
private theorem n12876_0_0j6 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12876_0_0v (fun _ => activeSpan144) n12876_0_0t6
private theorem n12876_0_0j7 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12876_0_0v (by simp) n12876_0_0t7
private theorem n12876_0_0j8 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12876_0_0v (by simp) n12876_0_0t8
private theorem n12876_0_0j9 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12876_0_0v (by simp) n12876_0_0t9
private theorem n12876_0_0j4 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12876_valid endpointValue12877_valid endpointPass12876_4
private theorem n12876_0_0j10 : SpanFeatureComponent (atomOwner ⟨12876,by decide⟩) 144 (⟨511570601,707788800,by decide,by decide⟩ : ℚ) (⟨199843,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12876_valid endpointValue12877_valid endpointPass12876_10
theorem atomReplay12876 : Numerics.SpanFeatureBounds (atomOwner ⟨12876,by decide⟩) (atomSpan ⟨12876,by decide⟩) (atomLeft ⟨12876,by decide⟩) (atomRight ⟨12876,by decide⟩) := by
  have hs : atomSpan ⟨12876,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12876,by decide⟩ = (⟨511570601,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12876,by decide⟩ = (⟨199843,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12876_0_0j0
  · exact n12876_0_0j1
  · exact n12876_0_0j2
  · exact n12876_0_0j3
  · exact n12876_0_0j4
  · exact n12876_0_0j5
  · exact n12876_0_0j6
  · exact n12876_0_0j7
  · exact n12876_0_0j8
  · exact n12876_0_0j9
  · exact n12876_0_0j10
private theorem n12877_0_0j0 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12877_0_0v (by simp) n12877_0_0t0
private theorem n12877_0_0j1 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12877_0_0v (by simp) n12877_0_0t1
private theorem n12877_0_0j2 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12877_0_0v (by simp) n12877_0_0t2
private theorem n12877_0_0j3 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12877_0_0v (by simp) n12877_0_0t3
private theorem n12877_0_0j5 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12877_0_0v (by simp) n12877_0_0t5
private theorem n12877_0_0j6 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12877_0_0v (fun _ => activeSpan144) n12877_0_0t6
private theorem n12877_0_0j7 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12877_0_0v (by simp) n12877_0_0t7
private theorem n12877_0_0j8 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12877_0_0v (by simp) n12877_0_0t8
private theorem n12877_0_0j9 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12877_0_0v (by simp) n12877_0_0t9
private theorem n12877_0_0j4 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12877_valid endpointValue12878_valid endpointPass12877_4
private theorem n12877_0_0j10 : SpanFeatureComponent (atomOwner ⟨12877,by decide⟩) 144 (⟨199843,276480,by decide,by decide⟩ : ℚ) (⟨18949093,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12877_valid endpointValue12878_valid endpointPass12877_10
theorem atomReplay12877 : Numerics.SpanFeatureBounds (atomOwner ⟨12877,by decide⟩) (atomSpan ⟨12877,by decide⟩) (atomLeft ⟨12877,by decide⟩) (atomRight ⟨12877,by decide⟩) := by
  have hs : atomSpan ⟨12877,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12877,by decide⟩ = (⟨199843,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12877,by decide⟩ = (⟨18949093,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12877_0_0j0
  · exact n12877_0_0j1
  · exact n12877_0_0j2
  · exact n12877_0_0j3
  · exact n12877_0_0j4
  · exact n12877_0_0j5
  · exact n12877_0_0j6
  · exact n12877_0_0j7
  · exact n12877_0_0j8
  · exact n12877_0_0j9
  · exact n12877_0_0j10
private theorem n12878_0_0j0 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12878_0_0v (by simp) n12878_0_0t0
private theorem n12878_0_0j1 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12878_0_0v (by simp) n12878_0_0t1
private theorem n12878_0_0j2 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12878_0_0v (by simp) n12878_0_0t2
private theorem n12878_0_0j3 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12878_0_0v (by simp) n12878_0_0t3
private theorem n12878_0_0j5 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12878_0_0v (by simp) n12878_0_0t5
private theorem n12878_0_0j6 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12878_0_0v (fun _ => activeSpan144) n12878_0_0t6
private theorem n12878_0_0j7 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12878_0_0v (by simp) n12878_0_0t7
private theorem n12878_0_0j8 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12878_0_0v (by simp) n12878_0_0t8
private theorem n12878_0_0j9 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12878_0_0v (by simp) n12878_0_0t9
private theorem n12878_0_0j4 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12878_valid endpointValue12879_valid endpointPass12878_4
private theorem n12878_0_0j10 : SpanFeatureComponent (atomOwner ⟨12878,by decide⟩) 144 (⟨18949093,26214400,by decide,by decide⟩ : ℚ) (⟨63956611,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12878_valid endpointValue12879_valid endpointPass12878_10
theorem atomReplay12878 : Numerics.SpanFeatureBounds (atomOwner ⟨12878,by decide⟩) (atomSpan ⟨12878,by decide⟩) (atomLeft ⟨12878,by decide⟩) (atomRight ⟨12878,by decide⟩) := by
  have hs : atomSpan ⟨12878,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12878,by decide⟩ = (⟨18949093,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12878,by decide⟩ = (⟨63956611,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12878_0_0j0
  · exact n12878_0_0j1
  · exact n12878_0_0j2
  · exact n12878_0_0j3
  · exact n12878_0_0j4
  · exact n12878_0_0j5
  · exact n12878_0_0j6
  · exact n12878_0_0j7
  · exact n12878_0_0j8
  · exact n12878_0_0j9
  · exact n12878_0_0j10
private theorem n12879_0_0j0 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12879_0_0v (by simp) n12879_0_0t0
private theorem n12879_0_0j1 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12879_0_0v (by simp) n12879_0_0t1
private theorem n12879_0_0j2 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12879_0_0v (by simp) n12879_0_0t2
private theorem n12879_0_0j3 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12879_0_0v (by simp) n12879_0_0t3
private theorem n12879_0_0j5 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12879_0_0v (by simp) n12879_0_0t5
private theorem n12879_0_0j6 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12879_0_0v (fun _ => activeSpan144) n12879_0_0t6
private theorem n12879_0_0j7 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12879_0_0v (by simp) n12879_0_0t7
private theorem n12879_0_0j8 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12879_0_0v (by simp) n12879_0_0t8
private theorem n12879_0_0j9 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12879_0_0v (by simp) n12879_0_0t9
private theorem n12879_0_0j4 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12879_valid endpointValue12880_valid endpointPass12879_4
private theorem n12879_0_0j10 : SpanFeatureComponent (atomOwner ⟨12879,by decide⟩) 144 (⟨63956611,88473600,by decide,by decide⟩ : ℚ) (⟨102336041,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12879_valid endpointValue12880_valid endpointPass12879_10
theorem atomReplay12879 : Numerics.SpanFeatureBounds (atomOwner ⟨12879,by decide⟩) (atomSpan ⟨12879,by decide⟩) (atomLeft ⟨12879,by decide⟩) (atomRight ⟨12879,by decide⟩) := by
  have hs : atomSpan ⟨12879,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12879,by decide⟩ = (⟨63956611,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12879,by decide⟩ = (⟨102336041,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12879_0_0j0
  · exact n12879_0_0j1
  · exact n12879_0_0j2
  · exact n12879_0_0j3
  · exact n12879_0_0j4
  · exact n12879_0_0j5
  · exact n12879_0_0j6
  · exact n12879_0_0j7
  · exact n12879_0_0j8
  · exact n12879_0_0j9
  · exact n12879_0_0j10
private theorem n12880_0_0j0 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12880_0_0v (by simp) n12880_0_0t0
private theorem n12880_0_0j1 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12880_0_0v (by simp) n12880_0_0t1
private theorem n12880_0_0j2 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12880_0_0v (by simp) n12880_0_0t2
private theorem n12880_0_0j3 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12880_0_0v (by simp) n12880_0_0t3
private theorem n12880_0_0j5 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12880_0_0v (by simp) n12880_0_0t5
private theorem n12880_0_0j6 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12880_0_0v (fun _ => activeSpan144) n12880_0_0t6
private theorem n12880_0_0j7 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12880_0_0v (by simp) n12880_0_0t7
private theorem n12880_0_0j8 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12880_0_0v (by simp) n12880_0_0t8
private theorem n12880_0_0j9 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12880_0_0v (by simp) n12880_0_0t9
private theorem n12880_0_0j4 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12880_valid endpointValue12881_valid endpointPass12880_4
private theorem n12880_0_0j10 : SpanFeatureComponent (atomOwner ⟨12880,by decide⟩) 144 (⟨102336041,141557760,by decide,by decide⟩ : ℚ) (⟨296127,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12880_valid endpointValue12881_valid endpointPass12880_10
theorem atomReplay12880 : Numerics.SpanFeatureBounds (atomOwner ⟨12880,by decide⟩) (atomSpan ⟨12880,by decide⟩) (atomLeft ⟨12880,by decide⟩) (atomRight ⟨12880,by decide⟩) := by
  have hs : atomSpan ⟨12880,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12880,by decide⟩ = (⟨102336041,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12880,by decide⟩ = (⟨296127,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12880_0_0j0
  · exact n12880_0_0j1
  · exact n12880_0_0j2
  · exact n12880_0_0j3
  · exact n12880_0_0j4
  · exact n12880_0_0j5
  · exact n12880_0_0j6
  · exact n12880_0_0j7
  · exact n12880_0_0j8
  · exact n12880_0_0j9
  · exact n12880_0_0j10
private theorem n12881_0_0j0 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12881_0_0v (by simp) n12881_0_0t0
private theorem n12881_0_0j1 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12881_0_0v (by simp) n12881_0_0t1
private theorem n12881_0_0j2 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12881_0_0v (by simp) n12881_0_0t2
private theorem n12881_0_0j3 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12881_0_0v (by simp) n12881_0_0t3
private theorem n12881_0_0j5 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12881_0_0v (by simp) n12881_0_0t5
private theorem n12881_0_0j6 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12881_0_0v (fun _ => activeSpan144) n12881_0_0t6
private theorem n12881_0_0j7 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12881_0_0v (by simp) n12881_0_0t7
private theorem n12881_0_0j8 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12881_0_0v (by simp) n12881_0_0t8
private theorem n12881_0_0j9 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12881_0_0v (by simp) n12881_0_0t9
private theorem n12881_0_0j4 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12881_valid endpointValue12882_valid endpointPass12881_4
private theorem n12881_0_0j10 : SpanFeatureComponent (atomOwner ⟨12881,by decide⟩) 144 (⟨296127,409600,by decide,by decide⟩ : ℚ) (⟨102346927,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12881_valid endpointValue12882_valid endpointPass12881_10
theorem atomReplay12881 : Numerics.SpanFeatureBounds (atomOwner ⟨12881,by decide⟩) (atomSpan ⟨12881,by decide⟩) (atomLeft ⟨12881,by decide⟩) (atomRight ⟨12881,by decide⟩) := by
  have hs : atomSpan ⟨12881,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12881,by decide⟩ = (⟨296127,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12881,by decide⟩ = (⟨102346927,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12881_0_0j0
  · exact n12881_0_0j1
  · exact n12881_0_0j2
  · exact n12881_0_0j3
  · exact n12881_0_0j4
  · exact n12881_0_0j5
  · exact n12881_0_0j6
  · exact n12881_0_0j7
  · exact n12881_0_0j8
  · exact n12881_0_0j9
  · exact n12881_0_0j10
private theorem n12882_0_0j0 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12882_0_0v (by simp) n12882_0_0t0
private theorem n12882_0_0j1 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12882_0_0v (by simp) n12882_0_0t1
private theorem n12882_0_0j2 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12882_0_0v (by simp) n12882_0_0t2
private theorem n12882_0_0j3 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12882_0_0v (by simp) n12882_0_0t3
private theorem n12882_0_0j5 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12882_0_0v (by simp) n12882_0_0t5
private theorem n12882_0_0j6 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12882_0_0v (fun _ => activeSpan144) n12882_0_0t6
private theorem n12882_0_0j7 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12882_0_0v (by simp) n12882_0_0t7
private theorem n12882_0_0j8 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12882_0_0v (by simp) n12882_0_0t8
private theorem n12882_0_0j9 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12882_0_0v (by simp) n12882_0_0t9
private theorem n12882_0_0j4 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12882_valid endpointValue12883_valid endpointPass12882_4
private theorem n12882_0_0j10 : SpanFeatureComponent (atomOwner ⟨12882,by decide⟩) 144 (⟨102346927,141557760,by decide,by decide⟩ : ℚ) (⟨63970217,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12882_valid endpointValue12883_valid endpointPass12882_10
theorem atomReplay12882 : Numerics.SpanFeatureBounds (atomOwner ⟨12882,by decide⟩) (atomSpan ⟨12882,by decide⟩) (atomLeft ⟨12882,by decide⟩) (atomRight ⟨12882,by decide⟩) := by
  have hs : atomSpan ⟨12882,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12882,by decide⟩ = (⟨102346927,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12882,by decide⟩ = (⟨63970217,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12882_0_0j0
  · exact n12882_0_0j1
  · exact n12882_0_0j2
  · exact n12882_0_0j3
  · exact n12882_0_0j4
  · exact n12882_0_0j5
  · exact n12882_0_0j6
  · exact n12882_0_0j7
  · exact n12882_0_0j8
  · exact n12882_0_0j9
  · exact n12882_0_0j10
private theorem n12883_0_0j0 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12883_0_0v (by simp) n12883_0_0t0
private theorem n12883_0_0j1 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12883_0_0v (by simp) n12883_0_0t1
private theorem n12883_0_0j2 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12883_0_0v (by simp) n12883_0_0t2
private theorem n12883_0_0j3 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12883_0_0v (by simp) n12883_0_0t3
private theorem n12883_0_0j5 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12883_0_0v (by simp) n12883_0_0t5
private theorem n12883_0_0j6 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12883_0_0v (fun _ => activeSpan144) n12883_0_0t6
private theorem n12883_0_0j7 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12883_0_0v (by simp) n12883_0_0t7
private theorem n12883_0_0j8 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12883_0_0v (by simp) n12883_0_0t8
private theorem n12883_0_0j9 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12883_0_0v (by simp) n12883_0_0t9
private theorem n12883_0_0j4 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12883_valid endpointValue12884_valid endpointPass12883_4
private theorem n12883_0_0j10 : SpanFeatureComponent (atomOwner ⟨12883,by decide⟩) 144 (⟨63970217,88473600,by decide,by decide⟩ : ℚ) (⟨18955139,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12883_valid endpointValue12884_valid endpointPass12883_10
theorem atomReplay12883 : Numerics.SpanFeatureBounds (atomOwner ⟨12883,by decide⟩) (atomSpan ⟨12883,by decide⟩) (atomLeft ⟨12883,by decide⟩) (atomRight ⟨12883,by decide⟩) := by
  have hs : atomSpan ⟨12883,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12883,by decide⟩ = (⟨63970217,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12883,by decide⟩ = (⟨18955139,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12883_0_0j0
  · exact n12883_0_0j1
  · exact n12883_0_0j2
  · exact n12883_0_0j3
  · exact n12883_0_0j4
  · exact n12883_0_0j5
  · exact n12883_0_0j6
  · exact n12883_0_0j7
  · exact n12883_0_0j8
  · exact n12883_0_0j9
  · exact n12883_0_0j10
private theorem n12884_0_0j0 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12884_0_0v (by simp) n12884_0_0t0
private theorem n12884_0_0j1 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12884_0_0v (by simp) n12884_0_0t1
private theorem n12884_0_0j2 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12884_0_0v (by simp) n12884_0_0t2
private theorem n12884_0_0j3 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12884_0_0v (by simp) n12884_0_0t3
private theorem n12884_0_0j5 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12884_0_0v (by simp) n12884_0_0t5
private theorem n12884_0_0j6 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12884_0_0v (fun _ => activeSpan144) n12884_0_0t6
private theorem n12884_0_0j7 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12884_0_0v (by simp) n12884_0_0t7
private theorem n12884_0_0j8 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12884_0_0v (by simp) n12884_0_0t8
private theorem n12884_0_0j9 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12884_0_0v (by simp) n12884_0_0t9
private theorem n12884_0_0j4 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12884_valid endpointValue12885_valid endpointPass12884_4
private theorem n12884_0_0j10 : SpanFeatureComponent (atomOwner ⟨12884,by decide⟩) 144 (⟨18955139,26214400,by decide,by decide⟩ : ℚ) (⟨24991,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12884_valid endpointValue12885_valid endpointPass12884_10
theorem atomReplay12884 : Numerics.SpanFeatureBounds (atomOwner ⟨12884,by decide⟩) (atomSpan ⟨12884,by decide⟩) (atomLeft ⟨12884,by decide⟩) (atomRight ⟨12884,by decide⟩) := by
  have hs : atomSpan ⟨12884,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12884,by decide⟩ = (⟨18955139,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12884,by decide⟩ = (⟨24991,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12884_0_0j0
  · exact n12884_0_0j1
  · exact n12884_0_0j2
  · exact n12884_0_0j3
  · exact n12884_0_0j4
  · exact n12884_0_0j5
  · exact n12884_0_0j6
  · exact n12884_0_0j7
  · exact n12884_0_0j8
  · exact n12884_0_0j9
  · exact n12884_0_0j10
private theorem n12885_0_0j0 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12885_0_0v (by simp) n12885_0_0t0
private theorem n12885_0_0j1 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12885_0_0v (by simp) n12885_0_0t1
private theorem n12885_0_0j2 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12885_0_0v (by simp) n12885_0_0t2
private theorem n12885_0_0j3 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12885_0_0v (by simp) n12885_0_0t3
private theorem n12885_0_0j5 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12885_0_0v (by simp) n12885_0_0t5
private theorem n12885_0_0j6 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12885_0_0v (fun _ => activeSpan144) n12885_0_0t6
private theorem n12885_0_0j7 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12885_0_0v (by simp) n12885_0_0t7
private theorem n12885_0_0j8 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12885_0_0v (by simp) n12885_0_0t8
private theorem n12885_0_0j9 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12885_0_0v (by simp) n12885_0_0t9
private theorem n12885_0_0j4 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12885_valid endpointValue12886_valid endpointPass12885_4
private theorem n12885_0_0j10 : SpanFeatureComponent (atomOwner ⟨12885,by decide⟩) 144 (⟨24991,34560,by decide,by decide⟩ : ℚ) (⟨511842511,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12885_valid endpointValue12886_valid endpointPass12885_10
theorem atomReplay12885 : Numerics.SpanFeatureBounds (atomOwner ⟨12885,by decide⟩) (atomSpan ⟨12885,by decide⟩) (atomLeft ⟨12885,by decide⟩) (atomRight ⟨12885,by decide⟩) := by
  have hs : atomSpan ⟨12885,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12885,by decide⟩ = (⟨24991,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12885,by decide⟩ = (⟨511842511,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12885_0_0j0
  · exact n12885_0_0j1
  · exact n12885_0_0j2
  · exact n12885_0_0j3
  · exact n12885_0_0j4
  · exact n12885_0_0j5
  · exact n12885_0_0j6
  · exact n12885_0_0j7
  · exact n12885_0_0j8
  · exact n12885_0_0j9
  · exact n12885_0_0j10
private theorem n12886_0_0j0 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12886_0_0v (by simp) n12886_0_0t0
private theorem n12886_0_0j1 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12886_0_0v (by simp) n12886_0_0t1
private theorem n12886_0_0j2 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12886_0_0v (by simp) n12886_0_0t2
private theorem n12886_0_0j3 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12886_0_0v (by simp) n12886_0_0t3
private theorem n12886_0_0j5 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12886_0_0v (by simp) n12886_0_0t5
private theorem n12886_0_0j6 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12886_0_0v (fun _ => activeSpan144) n12886_0_0t6
private theorem n12886_0_0j7 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12886_0_0v (by simp) n12886_0_0t7
private theorem n12886_0_0j8 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12886_0_0v (by simp) n12886_0_0t8
private theorem n12886_0_0j9 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12886_0_0v (by simp) n12886_0_0t9
private theorem n12886_0_0j4 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12886_valid endpointValue12887_valid endpointPass12886_4
private theorem n12886_0_0j10 : SpanFeatureComponent (atomOwner ⟨12886,by decide⟩) 144 (⟨511842511,707788800,by decide,by decide⟩ : ℚ) (⟨473953,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12886_valid endpointValue12887_valid endpointPass12886_10
theorem atomReplay12886 : Numerics.SpanFeatureBounds (atomOwner ⟨12886,by decide⟩) (atomSpan ⟨12886,by decide⟩) (atomLeft ⟨12886,by decide⟩) (atomRight ⟨12886,by decide⟩) := by
  have hs : atomSpan ⟨12886,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12886,by decide⟩ = (⟨511842511,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12886,by decide⟩ = (⟨473953,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12886_0_0j0
  · exact n12886_0_0j1
  · exact n12886_0_0j2
  · exact n12886_0_0j3
  · exact n12886_0_0j4
  · exact n12886_0_0j5
  · exact n12886_0_0j6
  · exact n12886_0_0j7
  · exact n12886_0_0j8
  · exact n12886_0_0j9
  · exact n12886_0_0j10
private theorem n12887_0_0j0 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12887_0_0v (by simp) n12887_0_0t0
private theorem n12887_0_0j1 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12887_0_0v (by simp) n12887_0_0t1
private theorem n12887_0_0j2 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12887_0_0v (by simp) n12887_0_0t2
private theorem n12887_0_0j3 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12887_0_0v (by simp) n12887_0_0t3
private theorem n12887_0_0j5 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12887_0_0v (by simp) n12887_0_0t5
private theorem n12887_0_0j6 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12887_0_0v (fun _ => activeSpan144) n12887_0_0t6
private theorem n12887_0_0j7 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12887_0_0v (by simp) n12887_0_0t7
private theorem n12887_0_0j8 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12887_0_0v (by simp) n12887_0_0t8
private theorem n12887_0_0j9 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12887_0_0v (by simp) n12887_0_0t9
private theorem n12887_0_0j4 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12887_valid endpointValue12888_valid endpointPass12887_4
private theorem n12887_0_0j10 : SpanFeatureComponent (atomOwner ⟨12887,by decide⟩) 144 (⟨473953,655360,by decide,by decide⟩ : ℚ) (⟨511895861,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12887_valid endpointValue12888_valid endpointPass12887_10
theorem atomReplay12887 : Numerics.SpanFeatureBounds (atomOwner ⟨12887,by decide⟩) (atomSpan ⟨12887,by decide⟩) (atomLeft ⟨12887,by decide⟩) (atomRight ⟨12887,by decide⟩) := by
  have hs : atomSpan ⟨12887,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12887,by decide⟩ = (⟨473953,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12887,by decide⟩ = (⟨511895861,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12887_0_0j0
  · exact n12887_0_0j1
  · exact n12887_0_0j2
  · exact n12887_0_0j3
  · exact n12887_0_0j4
  · exact n12887_0_0j5
  · exact n12887_0_0j6
  · exact n12887_0_0j7
  · exact n12887_0_0j8
  · exact n12887_0_0j9
  · exact n12887_0_0j10
private theorem n12888_0_0j0 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12888_0_0v (by simp) n12888_0_0t0
private theorem n12888_0_0j1 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12888_0_0v (by simp) n12888_0_0t1
private theorem n12888_0_0j2 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12888_0_0v (by simp) n12888_0_0t2
private theorem n12888_0_0j3 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12888_0_0v (by simp) n12888_0_0t3
private theorem n12888_0_0j5 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12888_0_0v (by simp) n12888_0_0t5
private theorem n12888_0_0j6 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12888_0_0v (fun _ => activeSpan144) n12888_0_0t6
private theorem n12888_0_0j7 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12888_0_0v (by simp) n12888_0_0t7
private theorem n12888_0_0j8 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12888_0_0v (by simp) n12888_0_0t8
private theorem n12888_0_0j9 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12888_0_0v (by simp) n12888_0_0t9
private theorem n12888_0_0j4 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12888_valid endpointValue12889_valid endpointPass12888_4
private theorem n12888_0_0j10 : SpanFeatureComponent (atomOwner ⟨12888,by decide⟩) 144 (⟨511895861,707788800,by decide,by decide⟩ : ℚ) (⟨7998787,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12888_valid endpointValue12889_valid endpointPass12888_10
theorem atomReplay12888 : Numerics.SpanFeatureBounds (atomOwner ⟨12888,by decide⟩) (atomSpan ⟨12888,by decide⟩) (atomLeft ⟨12888,by decide⟩) (atomRight ⟨12888,by decide⟩) := by
  have hs : atomSpan ⟨12888,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12888,by decide⟩ = (⟨511895861,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12888,by decide⟩ = (⟨7998787,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12888_0_0j0
  · exact n12888_0_0j1
  · exact n12888_0_0j2
  · exact n12888_0_0j3
  · exact n12888_0_0j4
  · exact n12888_0_0j5
  · exact n12888_0_0j6
  · exact n12888_0_0j7
  · exact n12888_0_0j8
  · exact n12888_0_0j9
  · exact n12888_0_0j10
private theorem n12889_0_0j0 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12889_0_0v (by simp) n12889_0_0t0
private theorem n12889_0_0j1 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12889_0_0v (by simp) n12889_0_0t1
private theorem n12889_0_0j2 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12889_0_0v (by simp) n12889_0_0t2
private theorem n12889_0_0j3 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12889_0_0v (by simp) n12889_0_0t3
private theorem n12889_0_0j5 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12889_0_0v (by simp) n12889_0_0t5
private theorem n12889_0_0j6 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12889_0_0v (fun _ => activeSpan144) n12889_0_0t6
private theorem n12889_0_0j7 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12889_0_0v (by simp) n12889_0_0t7
private theorem n12889_0_0j8 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12889_0_0v (by simp) n12889_0_0t8
private theorem n12889_0_0j9 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12889_0_0v (by simp) n12889_0_0t9
private theorem n12889_0_0j4 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12889_valid endpointValue12890_valid endpointPass12889_4
private theorem n12889_0_0j10 : SpanFeatureComponent (atomOwner ⟨12889,by decide⟩) 144 (⟨7998787,11059200,by decide,by decide⟩ : ℚ) (⟨3792213,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12889_valid endpointValue12890_valid endpointPass12889_10
theorem atomReplay12889 : Numerics.SpanFeatureBounds (atomOwner ⟨12889,by decide⟩) (atomSpan ⟨12889,by decide⟩) (atomLeft ⟨12889,by decide⟩) (atomRight ⟨12889,by decide⟩) := by
  have hs : atomSpan ⟨12889,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12889,by decide⟩ = (⟨7998787,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12889,by decide⟩ = (⟨3792213,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12889_0_0j0
  · exact n12889_0_0j1
  · exact n12889_0_0j2
  · exact n12889_0_0j3
  · exact n12889_0_0j4
  · exact n12889_0_0j5
  · exact n12889_0_0j6
  · exact n12889_0_0j7
  · exact n12889_0_0j8
  · exact n12889_0_0j9
  · exact n12889_0_0j10
private theorem n12890_0_0j0 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12890_0_0v (by simp) n12890_0_0t0
private theorem n12890_0_0j1 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12890_0_0v (by simp) n12890_0_0t1
private theorem n12890_0_0j2 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12890_0_0v (by simp) n12890_0_0t2
private theorem n12890_0_0j3 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12890_0_0v (by simp) n12890_0_0t3
private theorem n12890_0_0j5 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12890_0_0v (by simp) n12890_0_0t5
private theorem n12890_0_0j6 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12890_0_0v (fun _ => activeSpan144) n12890_0_0t6
private theorem n12890_0_0j7 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12890_0_0v (by simp) n12890_0_0t7
private theorem n12890_0_0j8 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12890_0_0v (by simp) n12890_0_0t8
private theorem n12890_0_0j9 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12890_0_0v (by simp) n12890_0_0t9
private theorem n12890_0_0j4 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12890_valid endpointValue12891_valid endpointPass12890_4
private theorem n12890_0_0j10 : SpanFeatureComponent (atomOwner ⟨12890,by decide⟩) 144 (⟨3792213,5242880,by decide,by decide⟩ : ℚ) (⟨63996877,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12890_valid endpointValue12891_valid endpointPass12890_10
theorem atomReplay12890 : Numerics.SpanFeatureBounds (atomOwner ⟨12890,by decide⟩) (atomSpan ⟨12890,by decide⟩) (atomLeft ⟨12890,by decide⟩) (atomRight ⟨12890,by decide⟩) := by
  have hs : atomSpan ⟨12890,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12890,by decide⟩ = (⟨3792213,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12890,by decide⟩ = (⟨63996877,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12890_0_0j0
  · exact n12890_0_0j1
  · exact n12890_0_0j2
  · exact n12890_0_0j3
  · exact n12890_0_0j4
  · exact n12890_0_0j5
  · exact n12890_0_0j6
  · exact n12890_0_0j7
  · exact n12890_0_0j8
  · exact n12890_0_0j9
  · exact n12890_0_0j10
private theorem n12891_0_0j0 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12891_0_0v (by simp) n12891_0_0t0
private theorem n12891_0_0j1 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12891_0_0v (by simp) n12891_0_0t1
private theorem n12891_0_0j2 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12891_0_0v (by simp) n12891_0_0t2
private theorem n12891_0_0j3 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12891_0_0v (by simp) n12891_0_0t3
private theorem n12891_0_0j5 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12891_0_0v (by simp) n12891_0_0t5
private theorem n12891_0_0j6 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12891_0_0v (fun _ => activeSpan144) n12891_0_0t6
private theorem n12891_0_0j7 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12891_0_0v (by simp) n12891_0_0t7
private theorem n12891_0_0j8 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12891_0_0v (by simp) n12891_0_0t8
private theorem n12891_0_0j9 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12891_0_0v (by simp) n12891_0_0t9
private theorem n12891_0_0j4 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12891_valid endpointValue12892_valid endpointPass12891_4
private theorem n12891_0_0j10 : SpanFeatureComponent (atomOwner ⟨12891,by decide⟩) 144 (⟨63996877,88473600,by decide,by decide⟩ : ℚ) (⟨37039,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12891_valid endpointValue12892_valid endpointPass12891_10
theorem atomReplay12891 : Numerics.SpanFeatureBounds (atomOwner ⟨12891,by decide⟩) (atomSpan ⟨12891,by decide⟩) (atomLeft ⟨12891,by decide⟩) (atomRight ⟨12891,by decide⟩) := by
  have hs : atomSpan ⟨12891,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12891,by decide⟩ = (⟨63996877,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12891,by decide⟩ = (⟨37039,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12891_0_0j0
  · exact n12891_0_0j1
  · exact n12891_0_0j2
  · exact n12891_0_0j3
  · exact n12891_0_0j4
  · exact n12891_0_0j5
  · exact n12891_0_0j6
  · exact n12891_0_0j7
  · exact n12891_0_0j8
  · exact n12891_0_0j9
  · exact n12891_0_0j10
private theorem n12892_0_0j0 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12892_0_0v (by simp) n12892_0_0t0
private theorem n12892_0_0j1 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12892_0_0v (by simp) n12892_0_0t1
private theorem n12892_0_0j2 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12892_0_0v (by simp) n12892_0_0t2
private theorem n12892_0_0j3 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12892_0_0v (by simp) n12892_0_0t3
private theorem n12892_0_0j5 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12892_0_0v (by simp) n12892_0_0t5
private theorem n12892_0_0j6 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12892_0_0v (fun _ => activeSpan144) n12892_0_0t6
private theorem n12892_0_0j7 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12892_0_0v (by simp) n12892_0_0t7
private theorem n12892_0_0j8 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12892_0_0v (by simp) n12892_0_0t8
private theorem n12892_0_0j9 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12892_0_0v (by simp) n12892_0_0t9
private theorem n12892_0_0j4 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12892_valid endpointValue12893_valid endpointPass12892_4
private theorem n12892_0_0j10 : SpanFeatureComponent (atomOwner ⟨12892,by decide⟩) 144 (⟨37039,51200,by decide,by decide⟩ : ℚ) (⟨12801967,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12892_valid endpointValue12893_valid endpointPass12892_10
theorem atomReplay12892 : Numerics.SpanFeatureBounds (atomOwner ⟨12892,by decide⟩) (atomSpan ⟨12892,by decide⟩) (atomLeft ⟨12892,by decide⟩) (atomRight ⟨12892,by decide⟩) := by
  have hs : atomSpan ⟨12892,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12892,by decide⟩ = (⟨37039,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12892,by decide⟩ = (⟨12801967,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12892_0_0j0
  · exact n12892_0_0j1
  · exact n12892_0_0j2
  · exact n12892_0_0j3
  · exact n12892_0_0j4
  · exact n12892_0_0j5
  · exact n12892_0_0j6
  · exact n12892_0_0j7
  · exact n12892_0_0j8
  · exact n12892_0_0j9
  · exact n12892_0_0j10
private theorem n12893_0_0j0 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12893_0_0v (by simp) n12893_0_0t0
private theorem n12893_0_0j1 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12893_0_0v (by simp) n12893_0_0t1
private theorem n12893_0_0j2 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12893_0_0v (by simp) n12893_0_0t2
private theorem n12893_0_0j3 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12893_0_0v (by simp) n12893_0_0t3
private theorem n12893_0_0j5 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12893_0_0v (by simp) n12893_0_0t5
private theorem n12893_0_0j6 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12893_0_0v (fun _ => activeSpan144) n12893_0_0t6
private theorem n12893_0_0j7 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12893_0_0v (by simp) n12893_0_0t7
private theorem n12893_0_0j8 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12893_0_0v (by simp) n12893_0_0t8
private theorem n12893_0_0j9 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12893_0_0v (by simp) n12893_0_0t9
private theorem n12893_0_0j4 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12893_valid endpointValue12894_valid endpointPass12893_4
private theorem n12893_0_0j10 : SpanFeatureComponent (atomOwner ⟨12893,by decide⟩) 144 (⟨12801967,17694720,by decide,by decide⟩ : ℚ) (⟨320081,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12893_valid endpointValue12894_valid endpointPass12893_10
theorem atomReplay12893 : Numerics.SpanFeatureBounds (atomOwner ⟨12893,by decide⟩) (atomSpan ⟨12893,by decide⟩) (atomLeft ⟨12893,by decide⟩) (atomRight ⟨12893,by decide⟩) := by
  have hs : atomSpan ⟨12893,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12893,by decide⟩ = (⟨12801967,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12893,by decide⟩ = (⟨320081,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12893_0_0j0
  · exact n12893_0_0j1
  · exact n12893_0_0j2
  · exact n12893_0_0j3
  · exact n12893_0_0j4
  · exact n12893_0_0j5
  · exact n12893_0_0j6
  · exact n12893_0_0j7
  · exact n12893_0_0j8
  · exact n12893_0_0j9
  · exact n12893_0_0j10
private theorem n12894_0_0j0 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12894_0_0v (by simp) n12894_0_0t0
private theorem n12894_0_0j1 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12894_0_0v (by simp) n12894_0_0t1
private theorem n12894_0_0j2 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12894_0_0v (by simp) n12894_0_0t2
private theorem n12894_0_0j3 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12894_0_0v (by simp) n12894_0_0t3
private theorem n12894_0_0j5 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12894_0_0v (by simp) n12894_0_0t5
private theorem n12894_0_0j6 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12894_0_0v (fun _ => activeSpan144) n12894_0_0t6
private theorem n12894_0_0j7 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12894_0_0v (by simp) n12894_0_0t7
private theorem n12894_0_0j8 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12894_0_0v (by simp) n12894_0_0t8
private theorem n12894_0_0j9 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12894_0_0v (by simp) n12894_0_0t9
private theorem n12894_0_0j4 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12894_valid endpointValue12895_valid endpointPass12894_4
private theorem n12894_0_0j10 : SpanFeatureComponent (atomOwner ⟨12894,by decide⟩) 144 (⟨320081,442368,by decide,by decide⟩ : ℚ) (⟨2371203,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12894_valid endpointValue12895_valid endpointPass12894_10
theorem atomReplay12894 : Numerics.SpanFeatureBounds (atomOwner ⟨12894,by decide⟩) (atomSpan ⟨12894,by decide⟩) (atomLeft ⟨12894,by decide⟩) (atomRight ⟨12894,by decide⟩) := by
  have hs : atomSpan ⟨12894,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12894,by decide⟩ = (⟨320081,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12894,by decide⟩ = (⟨2371203,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12894_0_0j0
  · exact n12894_0_0j1
  · exact n12894_0_0j2
  · exact n12894_0_0j3
  · exact n12894_0_0j4
  · exact n12894_0_0j5
  · exact n12894_0_0j6
  · exact n12894_0_0j7
  · exact n12894_0_0j8
  · exact n12894_0_0j9
  · exact n12894_0_0j10
private theorem n12895_0_0j0 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12895_0_0v (by simp) n12895_0_0t0
private theorem n12895_0_0j1 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12895_0_0v (by simp) n12895_0_0t1
private theorem n12895_0_0j2 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12895_0_0v (by simp) n12895_0_0t2
private theorem n12895_0_0j3 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12895_0_0v (by simp) n12895_0_0t3
private theorem n12895_0_0j5 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12895_0_0v (by simp) n12895_0_0t5
private theorem n12895_0_0j6 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12895_0_0v (fun _ => activeSpan144) n12895_0_0t6
private theorem n12895_0_0j7 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12895_0_0v (by simp) n12895_0_0t7
private theorem n12895_0_0j8 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12895_0_0v (by simp) n12895_0_0t8
private theorem n12895_0_0j9 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12895_0_0v (by simp) n12895_0_0t9
private theorem n12895_0_0j4 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12895_valid endpointValue12896_valid endpointPass12895_4
private theorem n12895_0_0j10 : SpanFeatureComponent (atomOwner ⟨12895,by decide⟩) 144 (⟨2371203,3276800,by decide,by decide⟩ : ℚ) (⟨977,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12895_valid endpointValue12896_valid endpointPass12895_10
theorem atomReplay12895 : Numerics.SpanFeatureBounds (atomOwner ⟨12895,by decide⟩) (atomSpan ⟨12895,by decide⟩) (atomLeft ⟨12895,by decide⟩) (atomRight ⟨12895,by decide⟩) := by
  have hs : atomSpan ⟨12895,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12895,by decide⟩ = (⟨2371203,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12895,by decide⟩ = (⟨977,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12895_0_0j0
  · exact n12895_0_0j1
  · exact n12895_0_0j2
  · exact n12895_0_0j3
  · exact n12895_0_0j4
  · exact n12895_0_0j5
  · exact n12895_0_0j6
  · exact n12895_0_0j7
  · exact n12895_0_0j8
  · exact n12895_0_0j9
  · exact n12895_0_0j10

theorem replayPart402 : CoversIndices AtomReplayed 12864 12896 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12864 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12864
  · intro h
    exact atomReplay12865
  · intro h
    exact atomReplay12866
  · intro h
    exact atomReplay12867
  · intro h
    exact atomReplay12868
  · intro h
    exact atomReplay12869
  · intro h
    exact atomReplay12870
  · intro h
    exact atomReplay12871
  · intro h
    exact atomReplay12872
  · intro h
    exact atomReplay12873
  · intro h
    exact atomReplay12874
  · intro h
    exact atomReplay12875
  · intro h
    exact atomReplay12876
  · intro h
    exact atomReplay12877
  · intro h
    exact atomReplay12878
  · intro h
    exact atomReplay12879
  · intro h
    exact atomReplay12880
  · intro h
    exact atomReplay12881
  · intro h
    exact atomReplay12882
  · intro h
    exact atomReplay12883
  · intro h
    exact atomReplay12884
  · intro h
    exact atomReplay12885
  · intro h
    exact atomReplay12886
  · intro h
    exact atomReplay12887
  · intro h
    exact atomReplay12888
  · intro h
    exact atomReplay12889
  · intro h
    exact atomReplay12890
  · intro h
    exact atomReplay12891
  · intro h
    exact atomReplay12892
  · intro h
    exact atomReplay12893
  · intro h
    exact atomReplay12894
  · intro h
    exact atomReplay12895
end Frankl.CertificateFeature
