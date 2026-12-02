import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part391
import Frankl.CertificateFeatureReplay.Part389
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12512_0_0j0 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12512_0_0v (by simp) n12512_0_0t0
private theorem n12512_0_0j1 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12512_0_0v (by simp) n12512_0_0t1
private theorem n12512_0_0j2 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12512_0_0v (by simp) n12512_0_0t2
private theorem n12512_0_0j3 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12512_0_0v (by simp) n12512_0_0t3
private theorem n12512_0_0j5 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12512_0_0v (by simp) n12512_0_0t5
private theorem n12512_0_0j6 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12512_0_0v (fun _ => activeSpan141) n12512_0_0t6
private theorem n12512_0_0j7 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12512_0_0v (by simp) n12512_0_0t7
private theorem n12512_0_0j8 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12512_0_0v (by simp) n12512_0_0t8
private theorem n12512_0_0j9 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12512_0_0v (by simp) n12512_0_0t9
private theorem n12512_0_0j4 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12512_valid endpointValue12513_valid endpointPass12512_4
private theorem n12512_0_0j10 : SpanFeatureComponent (atomOwner ⟨12512,by decide⟩) 141 (⟨62669773,88473600,by decide,by decide⟩ : ℚ) (⟨501384313,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12512_valid endpointValue12513_valid endpointPass12512_10
theorem atomReplay12512 : Numerics.SpanFeatureBounds (atomOwner ⟨12512,by decide⟩) (atomSpan ⟨12512,by decide⟩) (atomLeft ⟨12512,by decide⟩) (atomRight ⟨12512,by decide⟩) := by
  have hs : atomSpan ⟨12512,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12512,by decide⟩ = (⟨62669773,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12512,by decide⟩ = (⟨501384313,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12512_0_0j0
  · exact n12512_0_0j1
  · exact n12512_0_0j2
  · exact n12512_0_0j3
  · exact n12512_0_0j4
  · exact n12512_0_0j5
  · exact n12512_0_0j6
  · exact n12512_0_0j7
  · exact n12512_0_0j8
  · exact n12512_0_0j9
  · exact n12512_0_0j10
private theorem n12513_0_0j0 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12513_0_0v (by simp) n12513_0_0t0
private theorem n12513_0_0j1 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12513_0_0v (by simp) n12513_0_0t1
private theorem n12513_0_0j2 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12513_0_0v (by simp) n12513_0_0t2
private theorem n12513_0_0j3 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12513_0_0v (by simp) n12513_0_0t3
private theorem n12513_0_0j5 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12513_0_0v (by simp) n12513_0_0t5
private theorem n12513_0_0j6 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12513_0_0v (fun _ => activeSpan141) n12513_0_0t6
private theorem n12513_0_0j7 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12513_0_0v (by simp) n12513_0_0t7
private theorem n12513_0_0j8 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12513_0_0v (by simp) n12513_0_0t8
private theorem n12513_0_0j9 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12513_0_0v (by simp) n12513_0_0t9
private theorem n12513_0_0j4 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12513_valid endpointValue12514_valid endpointPass12513_4
private theorem n12513_0_0j10 : SpanFeatureComponent (atomOwner ⟨12513,by decide⟩) 141 (⟨501384313,707788800,by decide,by decide⟩ : ℚ) (⟨36271,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12513_valid endpointValue12514_valid endpointPass12513_10
theorem atomReplay12513 : Numerics.SpanFeatureBounds (atomOwner ⟨12513,by decide⟩) (atomSpan ⟨12513,by decide⟩) (atomLeft ⟨12513,by decide⟩) (atomRight ⟨12513,by decide⟩) := by
  have hs : atomSpan ⟨12513,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12513,by decide⟩ = (⟨501384313,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12513,by decide⟩ = (⟨36271,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12513_0_0j0
  · exact n12513_0_0j1
  · exact n12513_0_0j2
  · exact n12513_0_0j3
  · exact n12513_0_0j4
  · exact n12513_0_0j5
  · exact n12513_0_0j6
  · exact n12513_0_0j7
  · exact n12513_0_0j8
  · exact n12513_0_0j9
  · exact n12513_0_0j10
private theorem n12514_0_0j0 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12514_0_0v (by simp) n12514_0_0t0
private theorem n12514_0_0j1 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12514_0_0v (by simp) n12514_0_0t1
private theorem n12514_0_0j2 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12514_0_0v (by simp) n12514_0_0t2
private theorem n12514_0_0j3 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12514_0_0v (by simp) n12514_0_0t3
private theorem n12514_0_0j5 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12514_0_0v (by simp) n12514_0_0t5
private theorem n12514_0_0j6 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12514_0_0v (fun _ => activeSpan141) n12514_0_0t6
private theorem n12514_0_0j7 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12514_0_0v (by simp) n12514_0_0t7
private theorem n12514_0_0j8 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12514_0_0v (by simp) n12514_0_0t8
private theorem n12514_0_0j9 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12514_0_0v (by simp) n12514_0_0t9
private theorem n12514_0_0j4 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12514_valid endpointValue12515_valid endpointPass12514_4
private theorem n12514_0_0j10 : SpanFeatureComponent (atomOwner ⟨12514,by decide⟩) 141 (⟨36271,51200,by decide,by decide⟩ : ℚ) (⟨501436151,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12514_valid endpointValue12515_valid endpointPass12514_10
theorem atomReplay12514 : Numerics.SpanFeatureBounds (atomOwner ⟨12514,by decide⟩) (atomSpan ⟨12514,by decide⟩) (atomLeft ⟨12514,by decide⟩) (atomRight ⟨12514,by decide⟩) := by
  have hs : atomSpan ⟨12514,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12514,by decide⟩ = (⟨36271,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12514,by decide⟩ = (⟨501436151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12514_0_0j0
  · exact n12514_0_0j1
  · exact n12514_0_0j2
  · exact n12514_0_0j3
  · exact n12514_0_0j4
  · exact n12514_0_0j5
  · exact n12514_0_0j6
  · exact n12514_0_0j7
  · exact n12514_0_0j8
  · exact n12514_0_0j9
  · exact n12514_0_0j10
private theorem n12515_0_0j0 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12515_0_0v (by simp) n12515_0_0t0
private theorem n12515_0_0j1 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12515_0_0v (by simp) n12515_0_0t1
private theorem n12515_0_0j2 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12515_0_0v (by simp) n12515_0_0t2
private theorem n12515_0_0j3 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12515_0_0v (by simp) n12515_0_0t3
private theorem n12515_0_0j5 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12515_0_0v (by simp) n12515_0_0t5
private theorem n12515_0_0j6 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12515_0_0v (fun _ => activeSpan141) n12515_0_0t6
private theorem n12515_0_0j7 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12515_0_0v (by simp) n12515_0_0t7
private theorem n12515_0_0j8 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12515_0_0v (by simp) n12515_0_0t8
private theorem n12515_0_0j9 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12515_0_0v (by simp) n12515_0_0t9
private theorem n12515_0_0j4 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12515_valid endpointValue12516_valid endpointPass12515_4
private theorem n12515_0_0j10 : SpanFeatureComponent (atomOwner ⟨12515,by decide⟩) 141 (⟨501436151,707788800,by decide,by decide⟩ : ℚ) (⟨62682731,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12515_valid endpointValue12516_valid endpointPass12515_10
theorem atomReplay12515 : Numerics.SpanFeatureBounds (atomOwner ⟨12515,by decide⟩) (atomSpan ⟨12515,by decide⟩) (atomLeft ⟨12515,by decide⟩) (atomRight ⟨12515,by decide⟩) := by
  have hs : atomSpan ⟨12515,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12515,by decide⟩ = (⟨501436151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12515,by decide⟩ = (⟨62682731,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12515_0_0j0
  · exact n12515_0_0j1
  · exact n12515_0_0j2
  · exact n12515_0_0j3
  · exact n12515_0_0j4
  · exact n12515_0_0j5
  · exact n12515_0_0j6
  · exact n12515_0_0j7
  · exact n12515_0_0j8
  · exact n12515_0_0j9
  · exact n12515_0_0j10
private theorem n12516_0_0j0 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12516_0_0v (by simp) n12516_0_0t0
private theorem n12516_0_0j1 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12516_0_0v (by simp) n12516_0_0t1
private theorem n12516_0_0j2 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12516_0_0v (by simp) n12516_0_0t2
private theorem n12516_0_0j3 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12516_0_0v (by simp) n12516_0_0t3
private theorem n12516_0_0j5 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12516_0_0v (by simp) n12516_0_0t5
private theorem n12516_0_0j6 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12516_0_0v (fun _ => activeSpan141) n12516_0_0t6
private theorem n12516_0_0j7 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12516_0_0v (by simp) n12516_0_0t7
private theorem n12516_0_0j8 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12516_0_0v (by simp) n12516_0_0t8
private theorem n12516_0_0j9 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12516_0_0v (by simp) n12516_0_0t9
private theorem n12516_0_0j4 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12516_valid endpointValue12517_valid endpointPass12516_4
private theorem n12516_0_0j10 : SpanFeatureComponent (atomOwner ⟨12516,by decide⟩) 141 (⟨62682731,88473600,by decide,by decide⟩ : ℚ) (⟨18573607,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12516_valid endpointValue12517_valid endpointPass12516_10
theorem atomReplay12516 : Numerics.SpanFeatureBounds (atomOwner ⟨12516,by decide⟩) (atomSpan ⟨12516,by decide⟩) (atomLeft ⟨12516,by decide⟩) (atomRight ⟨12516,by decide⟩) := by
  have hs : atomSpan ⟨12516,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12516,by decide⟩ = (⟨62682731,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12516,by decide⟩ = (⟨18573607,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12516_0_0j0
  · exact n12516_0_0j1
  · exact n12516_0_0j2
  · exact n12516_0_0j3
  · exact n12516_0_0j4
  · exact n12516_0_0j5
  · exact n12516_0_0j6
  · exact n12516_0_0j7
  · exact n12516_0_0j8
  · exact n12516_0_0j9
  · exact n12516_0_0j10
private theorem n12517_0_0j0 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12517_0_0v (by simp) n12517_0_0t0
private theorem n12517_0_0j1 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12517_0_0v (by simp) n12517_0_0t1
private theorem n12517_0_0j2 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12517_0_0v (by simp) n12517_0_0t2
private theorem n12517_0_0j3 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12517_0_0v (by simp) n12517_0_0t3
private theorem n12517_0_0j5 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12517_0_0v (by simp) n12517_0_0t5
private theorem n12517_0_0j6 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12517_0_0v (fun _ => activeSpan141) n12517_0_0t6
private theorem n12517_0_0j7 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12517_0_0v (by simp) n12517_0_0t7
private theorem n12517_0_0j8 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12517_0_0v (by simp) n12517_0_0t8
private theorem n12517_0_0j9 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12517_0_0v (by simp) n12517_0_0t9
private theorem n12517_0_0j4 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12517_valid endpointValue12518_valid endpointPass12517_4
private theorem n12517_0_0j10 : SpanFeatureComponent (atomOwner ⟨12517,by decide⟩) 141 (⟨18573607,26214400,by decide,by decide⟩ : ℚ) (⟨7836137,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12517_valid endpointValue12518_valid endpointPass12517_10
theorem atomReplay12517 : Numerics.SpanFeatureBounds (atomOwner ⟨12517,by decide⟩) (atomSpan ⟨12517,by decide⟩) (atomLeft ⟨12517,by decide⟩) (atomRight ⟨12517,by decide⟩) := by
  have hs : atomSpan ⟨12517,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12517,by decide⟩ = (⟨18573607,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12517,by decide⟩ = (⟨7836137,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12517_0_0j0
  · exact n12517_0_0j1
  · exact n12517_0_0j2
  · exact n12517_0_0j3
  · exact n12517_0_0j4
  · exact n12517_0_0j5
  · exact n12517_0_0j6
  · exact n12517_0_0j7
  · exact n12517_0_0j8
  · exact n12517_0_0j9
  · exact n12517_0_0j10
private theorem n12518_0_0j0 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12518_0_0v (by simp) n12518_0_0t0
private theorem n12518_0_0j1 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12518_0_0v (by simp) n12518_0_0t1
private theorem n12518_0_0j2 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12518_0_0v (by simp) n12518_0_0t2
private theorem n12518_0_0j3 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12518_0_0v (by simp) n12518_0_0t3
private theorem n12518_0_0j5 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12518_0_0v (by simp) n12518_0_0t5
private theorem n12518_0_0j6 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12518_0_0v (fun _ => activeSpan141) n12518_0_0t6
private theorem n12518_0_0j7 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12518_0_0v (by simp) n12518_0_0t7
private theorem n12518_0_0j8 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12518_0_0v (by simp) n12518_0_0t8
private theorem n12518_0_0j9 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12518_0_0v (by simp) n12518_0_0t9
private theorem n12518_0_0j4 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12518_valid endpointValue12519_valid endpointPass12518_4
private theorem n12518_0_0j10 : SpanFeatureComponent (atomOwner ⟨12518,by decide⟩) 141 (⟨7836137,11059200,by decide,by decide⟩ : ℚ) (⟨501537979,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12518_valid endpointValue12519_valid endpointPass12518_10
theorem atomReplay12518 : Numerics.SpanFeatureBounds (atomOwner ⟨12518,by decide⟩) (atomSpan ⟨12518,by decide⟩) (atomLeft ⟨12518,by decide⟩) (atomRight ⟨12518,by decide⟩) := by
  have hs : atomSpan ⟨12518,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12518,by decide⟩ = (⟨7836137,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12518,by decide⟩ = (⟨501537979,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12518_0_0j0
  · exact n12518_0_0j1
  · exact n12518_0_0j2
  · exact n12518_0_0j3
  · exact n12518_0_0j4
  · exact n12518_0_0j5
  · exact n12518_0_0j6
  · exact n12518_0_0j7
  · exact n12518_0_0j8
  · exact n12518_0_0j9
  · exact n12518_0_0j10
private theorem n12519_0_0j0 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12519_0_0v (by simp) n12519_0_0t0
private theorem n12519_0_0j1 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12519_0_0v (by simp) n12519_0_0t1
private theorem n12519_0_0j2 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12519_0_0v (by simp) n12519_0_0t2
private theorem n12519_0_0j3 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12519_0_0v (by simp) n12519_0_0t3
private theorem n12519_0_0j5 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12519_0_0v (by simp) n12519_0_0t5
private theorem n12519_0_0j6 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12519_0_0v (fun _ => activeSpan141) n12519_0_0t6
private theorem n12519_0_0j7 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12519_0_0v (by simp) n12519_0_0t7
private theorem n12519_0_0j8 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12519_0_0v (by simp) n12519_0_0t8
private theorem n12519_0_0j9 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12519_0_0v (by simp) n12519_0_0t9
private theorem n12519_0_0j4 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12519_valid endpointValue12520_valid endpointPass12519_4
private theorem n12519_0_0j10 : SpanFeatureComponent (atomOwner ⟨12519,by decide⟩) 141 (⟨501537979,707788800,by decide,by decide⟩ : ℚ) (⟨2322051,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12519_valid endpointValue12520_valid endpointPass12519_10
theorem atomReplay12519 : Numerics.SpanFeatureBounds (atomOwner ⟨12519,by decide⟩) (atomSpan ⟨12519,by decide⟩) (atomLeft ⟨12519,by decide⟩) (atomRight ⟨12519,by decide⟩) := by
  have hs : atomSpan ⟨12519,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12519,by decide⟩ = (⟨501537979,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12519,by decide⟩ = (⟨2322051,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12519_0_0j0
  · exact n12519_0_0j1
  · exact n12519_0_0j2
  · exact n12519_0_0j3
  · exact n12519_0_0j4
  · exact n12519_0_0j5
  · exact n12519_0_0j6
  · exact n12519_0_0j7
  · exact n12519_0_0j8
  · exact n12519_0_0j9
  · exact n12519_0_0j10
private theorem n12520_0_0j0 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12520_0_0v (by simp) n12520_0_0t0
private theorem n12520_0_0j1 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12520_0_0v (by simp) n12520_0_0t1
private theorem n12520_0_0j2 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12520_0_0v (by simp) n12520_0_0t2
private theorem n12520_0_0j3 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12520_0_0v (by simp) n12520_0_0t3
private theorem n12520_0_0j5 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12520_0_0v (by simp) n12520_0_0t5
private theorem n12520_0_0j6 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12520_0_0v (fun _ => activeSpan141) n12520_0_0t6
private theorem n12520_0_0j7 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12520_0_0v (by simp) n12520_0_0t7
private theorem n12520_0_0j8 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12520_0_0v (by simp) n12520_0_0t8
private theorem n12520_0_0j9 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12520_0_0v (by simp) n12520_0_0t9
private theorem n12520_0_0j4 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12520_valid endpointValue12521_valid endpointPass12520_4
private theorem n12520_0_0j10 : SpanFeatureComponent (atomOwner ⟨12520,by decide⟩) 141 (⟨2322051,3276800,by decide,by decide⟩ : ℚ) (⟨501587873,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12520_valid endpointValue12521_valid endpointPass12520_10
theorem atomReplay12520 : Numerics.SpanFeatureBounds (atomOwner ⟨12520,by decide⟩) (atomSpan ⟨12520,by decide⟩) (atomLeft ⟨12520,by decide⟩) (atomRight ⟨12520,by decide⟩) := by
  have hs : atomSpan ⟨12520,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12520,by decide⟩ = (⟨2322051,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12520,by decide⟩ = (⟨501587873,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12520_0_0j0
  · exact n12520_0_0j1
  · exact n12520_0_0j2
  · exact n12520_0_0j3
  · exact n12520_0_0j4
  · exact n12520_0_0j5
  · exact n12520_0_0j6
  · exact n12520_0_0j7
  · exact n12520_0_0j8
  · exact n12520_0_0j9
  · exact n12520_0_0j10
private theorem n12521_0_0j0 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12521_0_0v (by simp) n12521_0_0t0
private theorem n12521_0_0j1 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12521_0_0v (by simp) n12521_0_0t1
private theorem n12521_0_0j2 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12521_0_0v (by simp) n12521_0_0t2
private theorem n12521_0_0j3 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12521_0_0v (by simp) n12521_0_0t3
private theorem n12521_0_0j5 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12521_0_0v (by simp) n12521_0_0t5
private theorem n12521_0_0j6 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12521_0_0v (fun _ => activeSpan141) n12521_0_0t6
private theorem n12521_0_0j7 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12521_0_0v (by simp) n12521_0_0t7
private theorem n12521_0_0j8 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12521_0_0v (by simp) n12521_0_0t8
private theorem n12521_0_0j9 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12521_0_0v (by simp) n12521_0_0t9
private theorem n12521_0_0j4 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12521_valid endpointValue12522_valid endpointPass12521_4
private theorem n12521_0_0j10 : SpanFeatureComponent (atomOwner ⟨12521,by decide⟩) 141 (⟨501587873,707788800,by decide,by decide⟩ : ℚ) (⟨3827,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12521_valid endpointValue12522_valid endpointPass12521_10
theorem atomReplay12521 : Numerics.SpanFeatureBounds (atomOwner ⟨12521,by decide⟩) (atomSpan ⟨12521,by decide⟩) (atomLeft ⟨12521,by decide⟩) (atomRight ⟨12521,by decide⟩) := by
  have hs : atomSpan ⟨12521,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12521,by decide⟩ = (⟨501587873,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12521,by decide⟩ = (⟨3827,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12521_0_0j0
  · exact n12521_0_0j1
  · exact n12521_0_0j2
  · exact n12521_0_0j3
  · exact n12521_0_0j4
  · exact n12521_0_0j5
  · exact n12521_0_0j6
  · exact n12521_0_0j7
  · exact n12521_0_0j8
  · exact n12521_0_0j9
  · exact n12521_0_0j10
private theorem n12522_0_0j0 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12522_0_0v (by simp) n12522_0_0t0
private theorem n12522_0_0j1 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12522_0_0v (by simp) n12522_0_0t1
private theorem n12522_0_0j2 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12522_0_0v (by simp) n12522_0_0t2
private theorem n12522_0_0j3 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12522_0_0v (by simp) n12522_0_0t3
private theorem n12522_0_0j5 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12522_0_0v (by simp) n12522_0_0t5
private theorem n12522_0_0j6 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12522_0_0v (fun _ => activeSpan141) n12522_0_0t6
private theorem n12522_0_0j7 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12522_0_0v (by simp) n12522_0_0t7
private theorem n12522_0_0j8 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12522_0_0v (by simp) n12522_0_0t8
private theorem n12522_0_0j9 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12522_0_0v (by simp) n12522_0_0t9
private theorem n12522_0_0j4 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12522_valid endpointValue12523_valid endpointPass12522_4
private theorem n12522_0_0j10 : SpanFeatureComponent (atomOwner ⟨12522,by decide⟩) 141 (⟨3827,5400,by decide,by decide⟩ : ℚ) (⟨18579149,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12522_valid endpointValue12523_valid endpointPass12522_10
theorem atomReplay12522 : Numerics.SpanFeatureBounds (atomOwner ⟨12522,by decide⟩) (atomSpan ⟨12522,by decide⟩) (atomLeft ⟨12522,by decide⟩) (atomRight ⟨12522,by decide⟩) := by
  have hs : atomSpan ⟨12522,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12522,by decide⟩ = (⟨3827,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12522,by decide⟩ = (⟨18579149,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12522_0_0j0
  · exact n12522_0_0j1
  · exact n12522_0_0j2
  · exact n12522_0_0j3
  · exact n12522_0_0j4
  · exact n12522_0_0j5
  · exact n12522_0_0j6
  · exact n12522_0_0j7
  · exact n12522_0_0j8
  · exact n12522_0_0j9
  · exact n12522_0_0j10
private theorem n12523_0_0j0 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12523_0_0v (by simp) n12523_0_0t0
private theorem n12523_0_0j1 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12523_0_0v (by simp) n12523_0_0t1
private theorem n12523_0_0j2 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12523_0_0v (by simp) n12523_0_0t2
private theorem n12523_0_0j3 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12523_0_0v (by simp) n12523_0_0t3
private theorem n12523_0_0j5 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12523_0_0v (by simp) n12523_0_0t5
private theorem n12523_0_0j6 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12523_0_0v (fun _ => activeSpan141) n12523_0_0t6
private theorem n12523_0_0j7 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12523_0_0v (by simp) n12523_0_0t7
private theorem n12523_0_0j8 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12523_0_0v (by simp) n12523_0_0t8
private theorem n12523_0_0j9 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12523_0_0v (by simp) n12523_0_0t9
private theorem n12523_0_0j4 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12523_valid endpointValue12524_valid endpointPass12523_4
private theorem n12523_0_0j10 : SpanFeatureComponent (atomOwner ⟨12523,by decide⟩) 141 (⟨18579149,26214400,by decide,by decide⟩ : ℚ) (⟨62707663,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12523_valid endpointValue12524_valid endpointPass12523_10
theorem atomReplay12523 : Numerics.SpanFeatureBounds (atomOwner ⟨12523,by decide⟩) (atomSpan ⟨12523,by decide⟩) (atomLeft ⟨12523,by decide⟩) (atomRight ⟨12523,by decide⟩) := by
  have hs : atomSpan ⟨12523,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12523,by decide⟩ = (⟨18579149,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12523,by decide⟩ = (⟨62707663,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12523_0_0j0
  · exact n12523_0_0j1
  · exact n12523_0_0j2
  · exact n12523_0_0j3
  · exact n12523_0_0j4
  · exact n12523_0_0j5
  · exact n12523_0_0j6
  · exact n12523_0_0j7
  · exact n12523_0_0j8
  · exact n12523_0_0j9
  · exact n12523_0_0j10
private theorem n12524_0_0j0 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12524_0_0v (by simp) n12524_0_0t0
private theorem n12524_0_0j1 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12524_0_0v (by simp) n12524_0_0t1
private theorem n12524_0_0j2 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12524_0_0v (by simp) n12524_0_0t2
private theorem n12524_0_0j3 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12524_0_0v (by simp) n12524_0_0t3
private theorem n12524_0_0j5 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12524_0_0v (by simp) n12524_0_0t5
private theorem n12524_0_0j6 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12524_0_0v (fun _ => activeSpan141) n12524_0_0t6
private theorem n12524_0_0j7 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12524_0_0v (by simp) n12524_0_0t7
private theorem n12524_0_0j8 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12524_0_0v (by simp) n12524_0_0t8
private theorem n12524_0_0j9 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12524_0_0v (by simp) n12524_0_0t9
private theorem n12524_0_0j4 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12524_valid endpointValue12525_valid endpointPass12524_4
private theorem n12524_0_0j10 : SpanFeatureComponent (atomOwner ⟨12524,by decide⟩) 141 (⟨62707663,88473600,by decide,by decide⟩ : ℚ) (⟨501685381,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12524_valid endpointValue12525_valid endpointPass12524_10
theorem atomReplay12524 : Numerics.SpanFeatureBounds (atomOwner ⟨12524,by decide⟩) (atomSpan ⟨12524,by decide⟩) (atomLeft ⟨12524,by decide⟩) (atomRight ⟨12524,by decide⟩) := by
  have hs : atomSpan ⟨12524,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12524,by decide⟩ = (⟨62707663,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12524,by decide⟩ = (⟨501685381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12524_0_0j0
  · exact n12524_0_0j1
  · exact n12524_0_0j2
  · exact n12524_0_0j3
  · exact n12524_0_0j4
  · exact n12524_0_0j5
  · exact n12524_0_0j6
  · exact n12524_0_0j7
  · exact n12524_0_0j8
  · exact n12524_0_0j9
  · exact n12524_0_0j10
private theorem n12525_0_0j0 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12525_0_0v (by simp) n12525_0_0t0
private theorem n12525_0_0j1 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12525_0_0v (by simp) n12525_0_0t1
private theorem n12525_0_0j2 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12525_0_0v (by simp) n12525_0_0t2
private theorem n12525_0_0j3 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12525_0_0v (by simp) n12525_0_0t3
private theorem n12525_0_0j5 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12525_0_0v (by simp) n12525_0_0t5
private theorem n12525_0_0j6 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12525_0_0v (fun _ => activeSpan141) n12525_0_0t6
private theorem n12525_0_0j7 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12525_0_0v (by simp) n12525_0_0t7
private theorem n12525_0_0j8 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12525_0_0v (by simp) n12525_0_0t8
private theorem n12525_0_0j9 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12525_0_0v (by simp) n12525_0_0t9
private theorem n12525_0_0j4 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12525_valid endpointValue12526_valid endpointPass12525_4
private theorem n12525_0_0j10 : SpanFeatureComponent (atomOwner ⟨12525,by decide⟩) 141 (⟨501685381,707788800,by decide,by decide⟩ : ℚ) (⟨290341,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12525_valid endpointValue12526_valid endpointPass12525_10
theorem atomReplay12525 : Numerics.SpanFeatureBounds (atomOwner ⟨12525,by decide⟩) (atomSpan ⟨12525,by decide⟩) (atomLeft ⟨12525,by decide⟩) (atomRight ⟨12525,by decide⟩) := by
  have hs : atomSpan ⟨12525,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12525,by decide⟩ = (⟨501685381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12525,by decide⟩ = (⟨290341,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12525_0_0j0
  · exact n12525_0_0j1
  · exact n12525_0_0j2
  · exact n12525_0_0j3
  · exact n12525_0_0j4
  · exact n12525_0_0j5
  · exact n12525_0_0j6
  · exact n12525_0_0j7
  · exact n12525_0_0j8
  · exact n12525_0_0j9
  · exact n12525_0_0j10
private theorem n12526_0_0j0 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12526_0_0v (by simp) n12526_0_0t0
private theorem n12526_0_0j1 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12526_0_0v (by simp) n12526_0_0t1
private theorem n12526_0_0j2 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12526_0_0v (by simp) n12526_0_0t2
private theorem n12526_0_0j3 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12526_0_0v (by simp) n12526_0_0t3
private theorem n12526_0_0j5 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12526_0_0v (by simp) n12526_0_0t5
private theorem n12526_0_0j6 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12526_0_0v (fun _ => activeSpan141) n12526_0_0t6
private theorem n12526_0_0j7 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12526_0_0v (by simp) n12526_0_0t7
private theorem n12526_0_0j8 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12526_0_0v (by simp) n12526_0_0t8
private theorem n12526_0_0j9 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12526_0_0v (by simp) n12526_0_0t9
private theorem n12526_0_0j4 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12526_valid endpointValue12527_valid endpointPass12526_4
private theorem n12526_0_0j10 : SpanFeatureComponent (atomOwner ⟨12526,by decide⟩) 141 (⟨290341,409600,by decide,by decide⟩ : ℚ) (⟨501732899,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12526_valid endpointValue12527_valid endpointPass12526_10
theorem atomReplay12526 : Numerics.SpanFeatureBounds (atomOwner ⟨12526,by decide⟩) (atomSpan ⟨12526,by decide⟩) (atomLeft ⟨12526,by decide⟩) (atomRight ⟨12526,by decide⟩) := by
  have hs : atomSpan ⟨12526,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12526,by decide⟩ = (⟨290341,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12526,by decide⟩ = (⟨501732899,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12526_0_0j0
  · exact n12526_0_0j1
  · exact n12526_0_0j2
  · exact n12526_0_0j3
  · exact n12526_0_0j4
  · exact n12526_0_0j5
  · exact n12526_0_0j6
  · exact n12526_0_0j7
  · exact n12526_0_0j8
  · exact n12526_0_0j9
  · exact n12526_0_0j10
private theorem n12527_0_0j0 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12527_0_0v (by simp) n12527_0_0t0
private theorem n12527_0_0j1 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12527_0_0v (by simp) n12527_0_0t1
private theorem n12527_0_0j2 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12527_0_0v (by simp) n12527_0_0t2
private theorem n12527_0_0j3 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12527_0_0v (by simp) n12527_0_0t3
private theorem n12527_0_0j5 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12527_0_0v (by simp) n12527_0_0t5
private theorem n12527_0_0j6 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12527_0_0v (fun _ => activeSpan141) n12527_0_0t6
private theorem n12527_0_0j7 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12527_0_0v (by simp) n12527_0_0t7
private theorem n12527_0_0j8 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12527_0_0v (by simp) n12527_0_0t8
private theorem n12527_0_0j9 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12527_0_0v (by simp) n12527_0_0t9
private theorem n12527_0_0j4 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12527_valid endpointValue12528_valid endpointPass12527_4
private theorem n12527_0_0j10 : SpanFeatureComponent (atomOwner ⟨12527,by decide⟩) 141 (⟨501732899,707788800,by decide,by decide⟩ : ℚ) (⟨62719541,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12527_valid endpointValue12528_valid endpointPass12527_10
theorem atomReplay12527 : Numerics.SpanFeatureBounds (atomOwner ⟨12527,by decide⟩) (atomSpan ⟨12527,by decide⟩) (atomLeft ⟨12527,by decide⟩) (atomRight ⟨12527,by decide⟩) := by
  have hs : atomSpan ⟨12527,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12527,by decide⟩ = (⟨501732899,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12527,by decide⟩ = (⟨62719541,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12527_0_0j0
  · exact n12527_0_0j1
  · exact n12527_0_0j2
  · exact n12527_0_0j3
  · exact n12527_0_0j4
  · exact n12527_0_0j5
  · exact n12527_0_0j6
  · exact n12527_0_0j7
  · exact n12527_0_0j8
  · exact n12527_0_0j9
  · exact n12527_0_0j10
private theorem n12528_0_0j0 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12528_0_0v (by simp) n12528_0_0t0
private theorem n12528_0_0j1 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12528_0_0v (by simp) n12528_0_0t1
private theorem n12528_0_0j2 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12528_0_0v (by simp) n12528_0_0t2
private theorem n12528_0_0j3 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12528_0_0v (by simp) n12528_0_0t3
private theorem n12528_0_0j5 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12528_0_0v (by simp) n12528_0_0t5
private theorem n12528_0_0j6 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12528_0_0v (fun _ => activeSpan141) n12528_0_0t6
private theorem n12528_0_0j7 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12528_0_0v (by simp) n12528_0_0t7
private theorem n12528_0_0j8 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12528_0_0v (by simp) n12528_0_0t8
private theorem n12528_0_0j9 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12528_0_0v (by simp) n12528_0_0t9
private theorem n12528_0_0j4 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12528_valid endpointValue12529_valid endpointPass12528_4
private theorem n12528_0_0j10 : SpanFeatureComponent (atomOwner ⟨12528,by decide⟩) 141 (⟨62719541,88473600,by decide,by decide⟩ : ℚ) (⟨18584427,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12528_valid endpointValue12529_valid endpointPass12528_10
theorem atomReplay12528 : Numerics.SpanFeatureBounds (atomOwner ⟨12528,by decide⟩) (atomSpan ⟨12528,by decide⟩) (atomLeft ⟨12528,by decide⟩) (atomRight ⟨12528,by decide⟩) := by
  have hs : atomSpan ⟨12528,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12528,by decide⟩ = (⟨62719541,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12528,by decide⟩ = (⟨18584427,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12528_0_0j0
  · exact n12528_0_0j1
  · exact n12528_0_0j2
  · exact n12528_0_0j3
  · exact n12528_0_0j4
  · exact n12528_0_0j5
  · exact n12528_0_0j6
  · exact n12528_0_0j7
  · exact n12528_0_0j8
  · exact n12528_0_0j9
  · exact n12528_0_0j10
private theorem n12529_0_0j0 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12529_0_0v (by simp) n12529_0_0t0
private theorem n12529_0_0j1 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12529_0_0v (by simp) n12529_0_0t1
private theorem n12529_0_0j2 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12529_0_0v (by simp) n12529_0_0t2
private theorem n12529_0_0j3 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12529_0_0v (by simp) n12529_0_0t3
private theorem n12529_0_0j5 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12529_0_0v (by simp) n12529_0_0t5
private theorem n12529_0_0j6 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12529_0_0v (fun _ => activeSpan141) n12529_0_0t6
private theorem n12529_0_0j7 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12529_0_0v (by simp) n12529_0_0t7
private theorem n12529_0_0j8 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12529_0_0v (by simp) n12529_0_0t8
private theorem n12529_0_0j9 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12529_0_0v (by simp) n12529_0_0t9
private theorem n12529_0_0j4 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12529_valid endpointValue12530_valid endpointPass12529_4
private theorem n12529_0_0j10 : SpanFeatureComponent (atomOwner ⟨12529,by decide⟩) 141 (⟨18584427,26214400,by decide,by decide⟩ : ℚ) (⟨980083,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12529_valid endpointValue12530_valid endpointPass12529_10
theorem atomReplay12529 : Numerics.SpanFeatureBounds (atomOwner ⟨12529,by decide⟩) (atomSpan ⟨12529,by decide⟩) (atomLeft ⟨12529,by decide⟩) (atomRight ⟨12529,by decide⟩) := by
  have hs : atomSpan ⟨12529,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12529,by decide⟩ = (⟨18584427,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12529,by decide⟩ = (⟨980083,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12529_0_0j0
  · exact n12529_0_0j1
  · exact n12529_0_0j2
  · exact n12529_0_0j3
  · exact n12529_0_0j4
  · exact n12529_0_0j5
  · exact n12529_0_0j6
  · exact n12529_0_0j7
  · exact n12529_0_0j8
  · exact n12529_0_0j9
  · exact n12529_0_0j10
private theorem n12530_0_0j0 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12530_0_0v (by simp) n12530_0_0t0
private theorem n12530_0_0j1 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12530_0_0v (by simp) n12530_0_0t1
private theorem n12530_0_0j2 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12530_0_0v (by simp) n12530_0_0t2
private theorem n12530_0_0j3 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12530_0_0v (by simp) n12530_0_0t3
private theorem n12530_0_0j5 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12530_0_0v (by simp) n12530_0_0t5
private theorem n12530_0_0j6 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12530_0_0v (fun _ => activeSpan141) n12530_0_0t6
private theorem n12530_0_0j7 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12530_0_0v (by simp) n12530_0_0t7
private theorem n12530_0_0j8 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12530_0_0v (by simp) n12530_0_0t8
private theorem n12530_0_0j9 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12530_0_0v (by simp) n12530_0_0t9
private theorem n12530_0_0j4 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12530_valid endpointValue12531_valid endpointPass12530_4
private theorem n12530_0_0j10 : SpanFeatureComponent (atomOwner ⟨12530,by decide⟩) 141 (⟨980083,1382400,by decide,by decide⟩ : ℚ) (⟨501825223,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12530_valid endpointValue12531_valid endpointPass12530_10
theorem atomReplay12530 : Numerics.SpanFeatureBounds (atomOwner ⟨12530,by decide⟩) (atomSpan ⟨12530,by decide⟩) (atomLeft ⟨12530,by decide⟩) (atomRight ⟨12530,by decide⟩) := by
  have hs : atomSpan ⟨12530,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12530,by decide⟩ = (⟨980083,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12530,by decide⟩ = (⟨501825223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12530_0_0j0
  · exact n12530_0_0j1
  · exact n12530_0_0j2
  · exact n12530_0_0j3
  · exact n12530_0_0j4
  · exact n12530_0_0j5
  · exact n12530_0_0j6
  · exact n12530_0_0j7
  · exact n12530_0_0j8
  · exact n12530_0_0j9
  · exact n12530_0_0j10
private theorem n12531_0_0j0 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12531_0_0v (by simp) n12531_0_0t0
private theorem n12531_0_0j1 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12531_0_0v (by simp) n12531_0_0t1
private theorem n12531_0_0j2 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12531_0_0v (by simp) n12531_0_0t2
private theorem n12531_0_0j3 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12531_0_0v (by simp) n12531_0_0t3
private theorem n12531_0_0j5 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12531_0_0v (by simp) n12531_0_0t5
private theorem n12531_0_0j6 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12531_0_0v (fun _ => activeSpan141) n12531_0_0t6
private theorem n12531_0_0j7 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12531_0_0v (by simp) n12531_0_0t7
private theorem n12531_0_0j8 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12531_0_0v (by simp) n12531_0_0t8
private theorem n12531_0_0j9 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12531_0_0v (by simp) n12531_0_0t9
private theorem n12531_0_0j4 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12531_valid endpointValue12532_valid endpointPass12531_4
private theorem n12531_0_0j10 : SpanFeatureComponent (atomOwner ⟨12531,by decide⟩) 141 (⟨501825223,707788800,by decide,by decide⟩ : ℚ) (⟨2323369,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12531_valid endpointValue12532_valid endpointPass12531_10
theorem atomReplay12531 : Numerics.SpanFeatureBounds (atomOwner ⟨12531,by decide⟩) (atomSpan ⟨12531,by decide⟩) (atomLeft ⟨12531,by decide⟩) (atomRight ⟨12531,by decide⟩) := by
  have hs : atomSpan ⟨12531,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12531,by decide⟩ = (⟨501825223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12531,by decide⟩ = (⟨2323369,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12531_0_0j0
  · exact n12531_0_0j1
  · exact n12531_0_0j2
  · exact n12531_0_0j3
  · exact n12531_0_0j4
  · exact n12531_0_0j5
  · exact n12531_0_0j6
  · exact n12531_0_0j7
  · exact n12531_0_0j8
  · exact n12531_0_0j9
  · exact n12531_0_0j10
private theorem n12532_0_0j0 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12532_0_0v (by simp) n12532_0_0t0
private theorem n12532_0_0j1 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12532_0_0v (by simp) n12532_0_0t1
private theorem n12532_0_0j2 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12532_0_0v (by simp) n12532_0_0t2
private theorem n12532_0_0j3 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12532_0_0v (by simp) n12532_0_0t3
private theorem n12532_0_0j5 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12532_0_0v (by simp) n12532_0_0t5
private theorem n12532_0_0j6 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12532_0_0v (fun _ => activeSpan141) n12532_0_0t6
private theorem n12532_0_0j7 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12532_0_0v (by simp) n12532_0_0t7
private theorem n12532_0_0j8 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12532_0_0v (by simp) n12532_0_0t8
private theorem n12532_0_0j9 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12532_0_0v (by simp) n12532_0_0t9
private theorem n12532_0_0j4 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12532_valid endpointValue12533_valid endpointPass12532_4
private theorem n12532_0_0j10 : SpanFeatureComponent (atomOwner ⟨12532,by decide⟩) 141 (⟨2323369,3276800,by decide,by decide⟩ : ℚ) (⟨501869933,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12532_valid endpointValue12533_valid endpointPass12532_10
theorem atomReplay12532 : Numerics.SpanFeatureBounds (atomOwner ⟨12532,by decide⟩) (atomSpan ⟨12532,by decide⟩) (atomLeft ⟨12532,by decide⟩) (atomRight ⟨12532,by decide⟩) := by
  have hs : atomSpan ⟨12532,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12532,by decide⟩ = (⟨2323369,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12532,by decide⟩ = (⟨501869933,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12532_0_0j0
  · exact n12532_0_0j1
  · exact n12532_0_0j2
  · exact n12532_0_0j3
  · exact n12532_0_0j4
  · exact n12532_0_0j5
  · exact n12532_0_0j6
  · exact n12532_0_0j7
  · exact n12532_0_0j8
  · exact n12532_0_0j9
  · exact n12532_0_0j10
private theorem n12533_0_0j0 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12533_0_0v (by simp) n12533_0_0t0
private theorem n12533_0_0j1 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12533_0_0v (by simp) n12533_0_0t1
private theorem n12533_0_0j2 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12533_0_0v (by simp) n12533_0_0t2
private theorem n12533_0_0j3 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12533_0_0v (by simp) n12533_0_0t3
private theorem n12533_0_0j5 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12533_0_0v (by simp) n12533_0_0t5
private theorem n12533_0_0j6 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12533_0_0v (fun _ => activeSpan141) n12533_0_0t6
private theorem n12533_0_0j7 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12533_0_0v (by simp) n12533_0_0t7
private theorem n12533_0_0j8 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12533_0_0v (by simp) n12533_0_0t8
private theorem n12533_0_0j9 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12533_0_0v (by simp) n12533_0_0t9
private theorem n12533_0_0j4 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12533_valid endpointValue12534_valid endpointPass12533_4
private theorem n12533_0_0j10 : SpanFeatureComponent (atomOwner ⟨12533,by decide⟩) 141 (⟨501869933,707788800,by decide,by decide⟩ : ℚ) (⟨7842061,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12533_valid endpointValue12534_valid endpointPass12533_10
theorem atomReplay12533 : Numerics.SpanFeatureBounds (atomOwner ⟨12533,by decide⟩) (atomSpan ⟨12533,by decide⟩) (atomLeft ⟨12533,by decide⟩) (atomRight ⟨12533,by decide⟩) := by
  have hs : atomSpan ⟨12533,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12533,by decide⟩ = (⟨501869933,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12533,by decide⟩ = (⟨7842061,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12533_0_0j0
  · exact n12533_0_0j1
  · exact n12533_0_0j2
  · exact n12533_0_0j3
  · exact n12533_0_0j4
  · exact n12533_0_0j5
  · exact n12533_0_0j6
  · exact n12533_0_0j7
  · exact n12533_0_0j8
  · exact n12533_0_0j9
  · exact n12533_0_0j10
private theorem n12534_0_0j0 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12534_0_0v (by simp) n12534_0_0t0
private theorem n12534_0_0j1 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12534_0_0v (by simp) n12534_0_0t1
private theorem n12534_0_0j2 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12534_0_0v (by simp) n12534_0_0t2
private theorem n12534_0_0j3 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12534_0_0v (by simp) n12534_0_0t3
private theorem n12534_0_0j5 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12534_0_0v (by simp) n12534_0_0t5
private theorem n12534_0_0j6 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12534_0_0v (fun _ => activeSpan141) n12534_0_0t6
private theorem n12534_0_0j7 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12534_0_0v (by simp) n12534_0_0t7
private theorem n12534_0_0j8 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12534_0_0v (by simp) n12534_0_0t8
private theorem n12534_0_0j9 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12534_0_0v (by simp) n12534_0_0t9
private theorem n12534_0_0j4 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12534_valid endpointValue12535_valid endpointPass12534_4
private theorem n12534_0_0j10 : SpanFeatureComponent (atomOwner ⟨12534,by decide⟩) 141 (⟨7842061,11059200,by decide,by decide⟩ : ℚ) (⟨18589393,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12534_valid endpointValue12535_valid endpointPass12534_10
theorem atomReplay12534 : Numerics.SpanFeatureBounds (atomOwner ⟨12534,by decide⟩) (atomSpan ⟨12534,by decide⟩) (atomLeft ⟨12534,by decide⟩) (atomRight ⟨12534,by decide⟩) := by
  have hs : atomSpan ⟨12534,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12534,by decide⟩ = (⟨7842061,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12534,by decide⟩ = (⟨18589393,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12534_0_0j0
  · exact n12534_0_0j1
  · exact n12534_0_0j2
  · exact n12534_0_0j3
  · exact n12534_0_0j4
  · exact n12534_0_0j5
  · exact n12534_0_0j6
  · exact n12534_0_0j7
  · exact n12534_0_0j8
  · exact n12534_0_0j9
  · exact n12534_0_0j10
private theorem n12535_0_0j0 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12535_0_0v (by simp) n12535_0_0t0
private theorem n12535_0_0j1 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12535_0_0v (by simp) n12535_0_0t1
private theorem n12535_0_0j2 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12535_0_0v (by simp) n12535_0_0t2
private theorem n12535_0_0j3 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12535_0_0v (by simp) n12535_0_0t3
private theorem n12535_0_0j5 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12535_0_0v (by simp) n12535_0_0t5
private theorem n12535_0_0j6 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12535_0_0v (fun _ => activeSpan141) n12535_0_0t6
private theorem n12535_0_0j7 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12535_0_0v (by simp) n12535_0_0t7
private theorem n12535_0_0j8 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12535_0_0v (by simp) n12535_0_0t8
private theorem n12535_0_0j9 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12535_0_0v (by simp) n12535_0_0t9
private theorem n12535_0_0j4 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12535_valid endpointValue12536_valid endpointPass12535_4
private theorem n12535_0_0j10 : SpanFeatureComponent (atomOwner ⟨12535,by decide⟩) 141 (⟨18589393,26214400,by decide,by decide⟩ : ℚ) (⟨62741881,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12535_valid endpointValue12536_valid endpointPass12535_10
theorem atomReplay12535 : Numerics.SpanFeatureBounds (atomOwner ⟨12535,by decide⟩) (atomSpan ⟨12535,by decide⟩) (atomLeft ⟨12535,by decide⟩) (atomRight ⟨12535,by decide⟩) := by
  have hs : atomSpan ⟨12535,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12535,by decide⟩ = (⟨18589393,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12535,by decide⟩ = (⟨62741881,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12535_0_0j0
  · exact n12535_0_0j1
  · exact n12535_0_0j2
  · exact n12535_0_0j3
  · exact n12535_0_0j4
  · exact n12535_0_0j5
  · exact n12535_0_0j6
  · exact n12535_0_0j7
  · exact n12535_0_0j8
  · exact n12535_0_0j9
  · exact n12535_0_0j10
private theorem n12536_0_0j0 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12536_0_0v (by simp) n12536_0_0t0
private theorem n12536_0_0j1 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12536_0_0v (by simp) n12536_0_0t1
private theorem n12536_0_0j2 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12536_0_0v (by simp) n12536_0_0t2
private theorem n12536_0_0j3 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12536_0_0v (by simp) n12536_0_0t3
private theorem n12536_0_0j5 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12536_0_0v (by simp) n12536_0_0t5
private theorem n12536_0_0j6 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12536_0_0v (fun _ => activeSpan141) n12536_0_0t6
private theorem n12536_0_0j7 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12536_0_0v (by simp) n12536_0_0t7
private theorem n12536_0_0j8 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12536_0_0v (by simp) n12536_0_0t8
private theorem n12536_0_0j9 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12536_0_0v (by simp) n12536_0_0t9
private theorem n12536_0_0j4 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12536_valid endpointValue12537_valid endpointPass12536_4
private theorem n12536_0_0j10 : SpanFeatureComponent (atomOwner ⟨12536,by decide⟩) 141 (⟨62741881,88473600,by decide,by decide⟩ : ℚ) (⟨501956209,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12536_valid endpointValue12537_valid endpointPass12536_10
theorem atomReplay12536 : Numerics.SpanFeatureBounds (atomOwner ⟨12536,by decide⟩) (atomSpan ⟨12536,by decide⟩) (atomLeft ⟨12536,by decide⟩) (atomRight ⟨12536,by decide⟩) := by
  have hs : atomSpan ⟨12536,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12536,by decide⟩ = (⟨62741881,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12536,by decide⟩ = (⟨501956209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12536_0_0j0
  · exact n12536_0_0j1
  · exact n12536_0_0j2
  · exact n12536_0_0j3
  · exact n12536_0_0j4
  · exact n12536_0_0j5
  · exact n12536_0_0j6
  · exact n12536_0_0j7
  · exact n12536_0_0j8
  · exact n12536_0_0j9
  · exact n12536_0_0j10
private theorem n12537_0_0j0 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12537_0_0v (by simp) n12537_0_0t0
private theorem n12537_0_0j1 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12537_0_0v (by simp) n12537_0_0t1
private theorem n12537_0_0j2 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12537_0_0v (by simp) n12537_0_0t2
private theorem n12537_0_0j3 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12537_0_0v (by simp) n12537_0_0t3
private theorem n12537_0_0j5 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12537_0_0v (by simp) n12537_0_0t5
private theorem n12537_0_0j6 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12537_0_0v (fun _ => activeSpan141) n12537_0_0t6
private theorem n12537_0_0j7 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12537_0_0v (by simp) n12537_0_0t7
private theorem n12537_0_0j8 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12537_0_0v (by simp) n12537_0_0t8
private theorem n12537_0_0j9 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12537_0_0v (by simp) n12537_0_0t9
private theorem n12537_0_0j4 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12537_valid endpointValue12538_valid endpointPass12537_4
private theorem n12537_0_0j10 : SpanFeatureComponent (atomOwner ⟨12537,by decide⟩) 141 (⟨501956209,707788800,by decide,by decide⟩ : ℚ) (⟨4539,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12537_valid endpointValue12538_valid endpointPass12537_10
theorem atomReplay12537 : Numerics.SpanFeatureBounds (atomOwner ⟨12537,by decide⟩) (atomSpan ⟨12537,by decide⟩) (atomLeft ⟨12537,by decide⟩) (atomRight ⟨12537,by decide⟩) := by
  have hs : atomSpan ⟨12537,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12537,by decide⟩ = (⟨501956209,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12537,by decide⟩ = (⟨4539,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12537_0_0j0
  · exact n12537_0_0j1
  · exact n12537_0_0j2
  · exact n12537_0_0j3
  · exact n12537_0_0j4
  · exact n12537_0_0j5
  · exact n12537_0_0j6
  · exact n12537_0_0j7
  · exact n12537_0_0j8
  · exact n12537_0_0j9
  · exact n12537_0_0j10
private theorem n12538_0_0j0 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12538_0_0v (by simp) n12538_0_0t0
private theorem n12538_0_0j1 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12538_0_0v (by simp) n12538_0_0t1
private theorem n12538_0_0j2 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12538_0_0v (by simp) n12538_0_0t2
private theorem n12538_0_0j3 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12538_0_0v (by simp) n12538_0_0t3
private theorem n12538_0_0j5 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12538_0_0v (by simp) n12538_0_0t5
private theorem n12538_0_0j6 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12538_0_0v (fun _ => activeSpan141) n12538_0_0t6
private theorem n12538_0_0j7 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12538_0_0v (by simp) n12538_0_0t7
private theorem n12538_0_0j8 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12538_0_0v (by simp) n12538_0_0t8
private theorem n12538_0_0j9 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12538_0_0v (by simp) n12538_0_0t9
private theorem n12538_0_0j4 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12538_valid endpointValue12539_valid endpointPass12538_4
private theorem n12538_0_0j10 : SpanFeatureComponent (atomOwner ⟨12538,by decide⟩) 141 (⟨4539,6400,by decide,by decide⟩ : ℚ) (⟨501997679,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12538_valid endpointValue12539_valid endpointPass12538_10
theorem atomReplay12538 : Numerics.SpanFeatureBounds (atomOwner ⟨12538,by decide⟩) (atomSpan ⟨12538,by decide⟩) (atomLeft ⟨12538,by decide⟩) (atomRight ⟨12538,by decide⟩) := by
  have hs : atomSpan ⟨12538,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12538,by decide⟩ = (⟨4539,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12538,by decide⟩ = (⟨501997679,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12538_0_0j0
  · exact n12538_0_0j1
  · exact n12538_0_0j2
  · exact n12538_0_0j3
  · exact n12538_0_0j4
  · exact n12538_0_0j5
  · exact n12538_0_0j6
  · exact n12538_0_0j7
  · exact n12538_0_0j8
  · exact n12538_0_0j9
  · exact n12538_0_0j10
private theorem n12539_0_0j0 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12539_0_0v (by simp) n12539_0_0t0
private theorem n12539_0_0j1 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12539_0_0v (by simp) n12539_0_0t1
private theorem n12539_0_0j2 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12539_0_0v (by simp) n12539_0_0t2
private theorem n12539_0_0j3 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12539_0_0v (by simp) n12539_0_0t3
private theorem n12539_0_0j5 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12539_0_0v (by simp) n12539_0_0t5
private theorem n12539_0_0j6 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12539_0_0v (fun _ => activeSpan141) n12539_0_0t6
private theorem n12539_0_0j7 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12539_0_0v (by simp) n12539_0_0t7
private theorem n12539_0_0j8 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12539_0_0v (by simp) n12539_0_0t8
private theorem n12539_0_0j9 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12539_0_0v (by simp) n12539_0_0t9
private theorem n12539_0_0j4 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12539_valid endpointValue12540_valid endpointPass12539_4
private theorem n12539_0_0j10 : SpanFeatureComponent (atomOwner ⟨12539,by decide⟩) 141 (⟨501997679,707788800,by decide,by decide⟩ : ℚ) (⟨62752247,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12539_valid endpointValue12540_valid endpointPass12539_10
theorem atomReplay12539 : Numerics.SpanFeatureBounds (atomOwner ⟨12539,by decide⟩) (atomSpan ⟨12539,by decide⟩) (atomLeft ⟨12539,by decide⟩) (atomRight ⟨12539,by decide⟩) := by
  have hs : atomSpan ⟨12539,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12539,by decide⟩ = (⟨501997679,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12539,by decide⟩ = (⟨62752247,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12539_0_0j0
  · exact n12539_0_0j1
  · exact n12539_0_0j2
  · exact n12539_0_0j3
  · exact n12539_0_0j4
  · exact n12539_0_0j5
  · exact n12539_0_0j6
  · exact n12539_0_0j7
  · exact n12539_0_0j8
  · exact n12539_0_0j9
  · exact n12539_0_0j10
private theorem n12540_0_0j0 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12540_0_0v (by simp) n12540_0_0t0
private theorem n12540_0_0j1 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12540_0_0v (by simp) n12540_0_0t1
private theorem n12540_0_0j2 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12540_0_0v (by simp) n12540_0_0t2
private theorem n12540_0_0j3 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12540_0_0v (by simp) n12540_0_0t3
private theorem n12540_0_0j5 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12540_0_0v (by simp) n12540_0_0t5
private theorem n12540_0_0j6 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12540_0_0v (fun _ => activeSpan141) n12540_0_0t6
private theorem n12540_0_0j7 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12540_0_0v (by simp) n12540_0_0t7
private theorem n12540_0_0j8 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12540_0_0v (by simp) n12540_0_0t8
private theorem n12540_0_0j9 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12540_0_0v (by simp) n12540_0_0t9
private theorem n12540_0_0j4 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12540_valid endpointValue12541_valid endpointPass12540_4
private theorem n12540_0_0j10 : SpanFeatureComponent (atomOwner ⟨12540,by decide⟩) 141 (⟨62752247,88473600,by decide,by decide⟩ : ℚ) (⟨18593999,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12540_valid endpointValue12541_valid endpointPass12540_10
theorem atomReplay12540 : Numerics.SpanFeatureBounds (atomOwner ⟨12540,by decide⟩) (atomSpan ⟨12540,by decide⟩) (atomLeft ⟨12540,by decide⟩) (atomRight ⟨12540,by decide⟩) := by
  have hs : atomSpan ⟨12540,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12540,by decide⟩ = (⟨62752247,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12540,by decide⟩ = (⟨18593999,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12540_0_0j0
  · exact n12540_0_0j1
  · exact n12540_0_0j2
  · exact n12540_0_0j3
  · exact n12540_0_0j4
  · exact n12540_0_0j5
  · exact n12540_0_0j6
  · exact n12540_0_0j7
  · exact n12540_0_0j8
  · exact n12540_0_0j9
  · exact n12540_0_0j10
private theorem n12541_0_0j0 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12541_0_0v (by simp) n12541_0_0t0
private theorem n12541_0_0j1 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12541_0_0v (by simp) n12541_0_0t1
private theorem n12541_0_0j2 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12541_0_0v (by simp) n12541_0_0t2
private theorem n12541_0_0j3 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12541_0_0v (by simp) n12541_0_0t3
private theorem n12541_0_0j5 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12541_0_0v (by simp) n12541_0_0t5
private theorem n12541_0_0j6 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12541_0_0v (fun _ => activeSpan141) n12541_0_0t6
private theorem n12541_0_0j7 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12541_0_0v (by simp) n12541_0_0t7
private theorem n12541_0_0j8 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12541_0_0v (by simp) n12541_0_0t8
private theorem n12541_0_0j9 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12541_0_0v (by simp) n12541_0_0t9
private theorem n12541_0_0j4 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12541_valid endpointValue12542_valid endpointPass12541_4
private theorem n12541_0_0j10 : SpanFeatureComponent (atomOwner ⟨12541,by decide⟩) 141 (⟨18593999,26214400,by decide,by decide⟩ : ℚ) (⟨7844651,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12541_valid endpointValue12542_valid endpointPass12541_10
theorem atomReplay12541 : Numerics.SpanFeatureBounds (atomOwner ⟨12541,by decide⟩) (atomSpan ⟨12541,by decide⟩) (atomLeft ⟨12541,by decide⟩) (atomRight ⟨12541,by decide⟩) := by
  have hs : atomSpan ⟨12541,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12541,by decide⟩ = (⟨18593999,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12541,by decide⟩ = (⟨7844651,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12541_0_0j0
  · exact n12541_0_0j1
  · exact n12541_0_0j2
  · exact n12541_0_0j3
  · exact n12541_0_0j4
  · exact n12541_0_0j5
  · exact n12541_0_0j6
  · exact n12541_0_0j7
  · exact n12541_0_0j8
  · exact n12541_0_0j9
  · exact n12541_0_0j10
private theorem n12542_0_0j0 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12542_0_0v (by simp) n12542_0_0t0
private theorem n12542_0_0j1 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12542_0_0v (by simp) n12542_0_0t1
private theorem n12542_0_0j2 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12542_0_0v (by simp) n12542_0_0t2
private theorem n12542_0_0j3 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12542_0_0v (by simp) n12542_0_0t3
private theorem n12542_0_0j5 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12542_0_0v (by simp) n12542_0_0t5
private theorem n12542_0_0j6 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12542_0_0v (fun _ => activeSpan141) n12542_0_0t6
private theorem n12542_0_0j7 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12542_0_0v (by simp) n12542_0_0t7
private theorem n12542_0_0j8 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12542_0_0v (by simp) n12542_0_0t8
private theorem n12542_0_0j9 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12542_0_0v (by simp) n12542_0_0t9
private theorem n12542_0_0j4 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12542_valid endpointValue12543_valid endpointPass12542_4
private theorem n12542_0_0j10 : SpanFeatureComponent (atomOwner ⟨12542,by decide⟩) 141 (⟨7844651,11059200,by decide,by decide⟩ : ℚ) (⟨502077043,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12542_valid endpointValue12543_valid endpointPass12542_10
theorem atomReplay12542 : Numerics.SpanFeatureBounds (atomOwner ⟨12542,by decide⟩) (atomSpan ⟨12542,by decide⟩) (atomLeft ⟨12542,by decide⟩) (atomRight ⟨12542,by decide⟩) := by
  have hs : atomSpan ⟨12542,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12542,by decide⟩ = (⟨7844651,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12542,by decide⟩ = (⟨502077043,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12542_0_0j0
  · exact n12542_0_0j1
  · exact n12542_0_0j2
  · exact n12542_0_0j3
  · exact n12542_0_0j4
  · exact n12542_0_0j5
  · exact n12542_0_0j6
  · exact n12542_0_0j7
  · exact n12542_0_0j8
  · exact n12542_0_0j9
  · exact n12542_0_0j10
private theorem n12543_0_0j0 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12543_0_0v (by simp) n12543_0_0t0
private theorem n12543_0_0j1 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12543_0_0v (by simp) n12543_0_0t1
private theorem n12543_0_0j2 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12543_0_0v (by simp) n12543_0_0t2
private theorem n12543_0_0j3 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12543_0_0v (by simp) n12543_0_0t3
private theorem n12543_0_0j5 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12543_0_0v (by simp) n12543_0_0t5
private theorem n12543_0_0j6 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12543_0_0v (fun _ => activeSpan141) n12543_0_0t6
private theorem n12543_0_0j7 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12543_0_0v (by simp) n12543_0_0t7
private theorem n12543_0_0j8 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12543_0_0v (by simp) n12543_0_0t8
private theorem n12543_0_0j9 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12543_0_0v (by simp) n12543_0_0t9
private theorem n12543_0_0j4 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12543_valid endpointValue12544_valid endpointPass12543_4
private theorem n12543_0_0j10 : SpanFeatureComponent (atomOwner ⟨12543,by decide⟩) 141 (⟨502077043,707788800,by decide,by decide⟩ : ℚ) (⟨2324519,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12543_valid endpointValue12544_valid endpointPass12543_10
theorem atomReplay12543 : Numerics.SpanFeatureBounds (atomOwner ⟨12543,by decide⟩) (atomSpan ⟨12543,by decide⟩) (atomLeft ⟨12543,by decide⟩) (atomRight ⟨12543,by decide⟩) := by
  have hs : atomSpan ⟨12543,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12543,by decide⟩ = (⟨502077043,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12543,by decide⟩ = (⟨2324519,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12543_0_0j0
  · exact n12543_0_0j1
  · exact n12543_0_0j2
  · exact n12543_0_0j3
  · exact n12543_0_0j4
  · exact n12543_0_0j5
  · exact n12543_0_0j6
  · exact n12543_0_0j7
  · exact n12543_0_0j8
  · exact n12543_0_0j9
  · exact n12543_0_0j10

theorem replayPart391 : CoversIndices AtomReplayed 12512 12544 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12512 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12512
  · intro h
    exact atomReplay12513
  · intro h
    exact atomReplay12514
  · intro h
    exact atomReplay12515
  · intro h
    exact atomReplay12516
  · intro h
    exact atomReplay12517
  · intro h
    exact atomReplay12518
  · intro h
    exact atomReplay12519
  · intro h
    exact atomReplay12520
  · intro h
    exact atomReplay12521
  · intro h
    exact atomReplay12522
  · intro h
    exact atomReplay12523
  · intro h
    exact atomReplay12524
  · intro h
    exact atomReplay12525
  · intro h
    exact atomReplay12526
  · intro h
    exact atomReplay12527
  · intro h
    exact atomReplay12528
  · intro h
    exact atomReplay12529
  · intro h
    exact atomReplay12530
  · intro h
    exact atomReplay12531
  · intro h
    exact atomReplay12532
  · intro h
    exact atomReplay12533
  · intro h
    exact atomReplay12534
  · intro h
    exact atomReplay12535
  · intro h
    exact atomReplay12536
  · intro h
    exact atomReplay12537
  · intro h
    exact atomReplay12538
  · intro h
    exact atomReplay12539
  · intro h
    exact atomReplay12540
  · intro h
    exact atomReplay12541
  · intro h
    exact atomReplay12542
  · intro h
    exact atomReplay12543
end Frankl.CertificateFeature
