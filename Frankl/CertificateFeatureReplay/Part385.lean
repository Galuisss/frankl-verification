import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part385
import Frankl.CertificateFeatureReplay.Part383
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12320_0_0j0 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12320_0_0v (by simp) n12320_0_0t0
private theorem n12320_0_0j1 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12320_0_0v (by simp) n12320_0_0t1
private theorem n12320_0_0j2 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12320_0_0v (by simp) n12320_0_0t2
private theorem n12320_0_0j3 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12320_0_0v (by simp) n12320_0_0t3
private theorem n12320_0_0j5 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12320_0_0v (by simp) n12320_0_0t5
private theorem n12320_0_0j6 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12320_0_0v (fun _ => activeSpan141) n12320_0_0t6
private theorem n12320_0_0j7 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12320_0_0v (by simp) n12320_0_0t7
private theorem n12320_0_0j8 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12320_0_0v (by simp) n12320_0_0t8
private theorem n12320_0_0j9 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12320_0_0v (by simp) n12320_0_0t9
private theorem n12320_0_0j4 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12320_valid endpointValue12321_valid endpointPass12320_4
private theorem n12320_0_0j10 : SpanFeatureComponent (atomOwner ⟨12320,by decide⟩) 141 (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12320_valid endpointValue12321_valid endpointPass12320_10
theorem atomReplay12320 : Numerics.SpanFeatureBounds (atomOwner ⟨12320,by decide⟩) (atomSpan ⟨12320,by decide⟩) (atomLeft ⟨12320,by decide⟩) (atomRight ⟨12320,by decide⟩) := by
  have hs : atomSpan ⟨12320,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12320,by decide⟩ = (⟨31963506119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12320,by decide⟩ = (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12320_0_0j0
  · exact n12320_0_0j1
  · exact n12320_0_0j2
  · exact n12320_0_0j3
  · exact n12320_0_0j4
  · exact n12320_0_0j5
  · exact n12320_0_0j6
  · exact n12320_0_0j7
  · exact n12320_0_0j8
  · exact n12320_0_0j9
  · exact n12320_0_0j10
private theorem n12321_0_0j0 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12321_0_0v (by simp) n12321_0_0t0
private theorem n12321_0_0j1 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12321_0_0v (by simp) n12321_0_0t1
private theorem n12321_0_0j2 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12321_0_0v (by simp) n12321_0_0t2
private theorem n12321_0_0j3 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12321_0_0v (by simp) n12321_0_0t3
private theorem n12321_0_0j5 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12321_0_0v (by simp) n12321_0_0t5
private theorem n12321_0_0j6 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12321_0_0v (fun _ => activeSpan141) n12321_0_0t6
private theorem n12321_0_0j7 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12321_0_0v (by simp) n12321_0_0t7
private theorem n12321_0_0j8 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12321_0_0v (by simp) n12321_0_0t8
private theorem n12321_0_0j9 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12321_0_0v (by simp) n12321_0_0t9
private theorem n12321_0_0j4 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12321_valid endpointValue12322_valid endpointPass12321_4
private theorem n12321_0_0j10 : SpanFeatureComponent (atomOwner ⟨12321,by decide⟩) 141 (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12321_valid endpointValue12322_valid endpointPass12321_10
theorem atomReplay12321 : Numerics.SpanFeatureBounds (atomOwner ⟨12321,by decide⟩) (atomSpan ⟨12321,by decide⟩) (atomLeft ⟨12321,by decide⟩) (atomRight ⟨12321,by decide⟩) := by
  have hs : atomSpan ⟨12321,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12321,by decide⟩ = (⟨3995476307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12321,by decide⟩ = (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12321_0_0j0
  · exact n12321_0_0j1
  · exact n12321_0_0j2
  · exact n12321_0_0j3
  · exact n12321_0_0j4
  · exact n12321_0_0j5
  · exact n12321_0_0j6
  · exact n12321_0_0j7
  · exact n12321_0_0j8
  · exact n12321_0_0j9
  · exact n12321_0_0j10
private theorem n12322_0_0j0 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12322_0_0v (by simp) n12322_0_0t0
private theorem n12322_0_0j1 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12322_0_0v (by simp) n12322_0_0t1
private theorem n12322_0_0j2 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12322_0_0v (by simp) n12322_0_0t2
private theorem n12322_0_0j3 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12322_0_0v (by simp) n12322_0_0t3
private theorem n12322_0_0j5 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12322_0_0v (by simp) n12322_0_0t5
private theorem n12322_0_0j6 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12322_0_0v (fun _ => activeSpan141) n12322_0_0t6
private theorem n12322_0_0j7 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12322_0_0v (by simp) n12322_0_0t7
private theorem n12322_0_0j8 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12322_0_0v (by simp) n12322_0_0t8
private theorem n12322_0_0j9 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12322_0_0v (by simp) n12322_0_0t9
private theorem n12322_0_0j4 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12322_valid endpointValue12323_valid endpointPass12322_4
private theorem n12322_0_0j10 : SpanFeatureComponent (atomOwner ⟨12322,by decide⟩) 141 (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) (⟨499444109,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12322_valid endpointValue12323_valid endpointPass12322_10
theorem atomReplay12322 : Numerics.SpanFeatureBounds (atomOwner ⟨12322,by decide⟩) (atomSpan ⟨12322,by decide⟩) (atomLeft ⟨12322,by decide⟩) (atomRight ⟨12322,by decide⟩) := by
  have hs : atomSpan ⟨12322,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12322,by decide⟩ = (⟨1183856151,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12322,by decide⟩ = (⟨499444109,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12322_0_0j0
  · exact n12322_0_0j1
  · exact n12322_0_0j2
  · exact n12322_0_0j3
  · exact n12322_0_0j4
  · exact n12322_0_0j5
  · exact n12322_0_0j6
  · exact n12322_0_0j7
  · exact n12322_0_0j8
  · exact n12322_0_0j9
  · exact n12322_0_0j10
private theorem n12323_0_0j0 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12323_0_0v (by simp) n12323_0_0t0
private theorem n12323_0_0j1 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12323_0_0v (by simp) n12323_0_0t1
private theorem n12323_0_0j2 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12323_0_0v (by simp) n12323_0_0t2
private theorem n12323_0_0j3 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12323_0_0v (by simp) n12323_0_0t3
private theorem n12323_0_0j5 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12323_0_0v (by simp) n12323_0_0t5
private theorem n12323_0_0j6 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12323_0_0v (fun _ => activeSpan141) n12323_0_0t6
private theorem n12323_0_0j7 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12323_0_0v (by simp) n12323_0_0t7
private theorem n12323_0_0j8 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12323_0_0v (by simp) n12323_0_0t8
private theorem n12323_0_0j9 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12323_0_0v (by simp) n12323_0_0t9
private theorem n12323_0_0j4 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12323_valid endpointValue12324_valid endpointPass12323_4
private theorem n12323_0_0j10 : SpanFeatureComponent (atomOwner ⟨12323,by decide⟩) 141 (⟨499444109,707788800,by decide,by decide⟩ : ℚ) (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12323_valid endpointValue12324_valid endpointPass12323_10
theorem atomReplay12323 : Numerics.SpanFeatureBounds (atomOwner ⟨12323,by decide⟩) (atomSpan ⟨12323,by decide⟩) (atomLeft ⟨12323,by decide⟩) (atomRight ⟨12323,by decide⟩) := by
  have hs : atomSpan ⟨12323,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12323,by decide⟩ = (⟨499444109,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12323,by decide⟩ = (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12323_0_0j0
  · exact n12323_0_0j1
  · exact n12323_0_0j2
  · exact n12323_0_0j3
  · exact n12323_0_0j4
  · exact n12323_0_0j5
  · exact n12323_0_0j6
  · exact n12323_0_0j7
  · exact n12323_0_0j8
  · exact n12323_0_0j9
  · exact n12323_0_0j10
private theorem n12324_0_0j0 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12324_0_0v (by simp) n12324_0_0t0
private theorem n12324_0_0j1 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12324_0_0v (by simp) n12324_0_0t1
private theorem n12324_0_0j2 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12324_0_0v (by simp) n12324_0_0t2
private theorem n12324_0_0j3 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12324_0_0v (by simp) n12324_0_0t3
private theorem n12324_0_0j5 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12324_0_0v (by simp) n12324_0_0t5
private theorem n12324_0_0j6 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12324_0_0v (fun _ => activeSpan141) n12324_0_0t6
private theorem n12324_0_0j7 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12324_0_0v (by simp) n12324_0_0t7
private theorem n12324_0_0j8 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12324_0_0v (by simp) n12324_0_0t8
private theorem n12324_0_0j9 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12324_0_0v (by simp) n12324_0_0t9
private theorem n12324_0_0j4 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12324_valid endpointValue12325_valid endpointPass12324_4
private theorem n12324_0_0j10 : SpanFeatureComponent (atomOwner ⟨12324,by decide⟩) 141 (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) (⟨147986299,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12324_valid endpointValue12325_valid endpointPass12324_10
theorem atomReplay12324 : Numerics.SpanFeatureBounds (atomOwner ⟨12324,by decide⟩) (atomSpan ⟨12324,by decide⟩) (atomLeft ⟨12324,by decide⟩) (atomRight ⟨12324,by decide⟩) := by
  have hs : atomSpan ⟨12324,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12324,by decide⟩ = (⟨31964731147,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12324,by decide⟩ = (⟨147986299,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12324_0_0j0
  · exact n12324_0_0j1
  · exact n12324_0_0j2
  · exact n12324_0_0j3
  · exact n12324_0_0j4
  · exact n12324_0_0j5
  · exact n12324_0_0j6
  · exact n12324_0_0j7
  · exact n12324_0_0j8
  · exact n12324_0_0j9
  · exact n12324_0_0j10
private theorem n12325_0_0j0 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12325_0_0v (by simp) n12325_0_0t0
private theorem n12325_0_0j1 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12325_0_0v (by simp) n12325_0_0t1
private theorem n12325_0_0j2 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12325_0_0v (by simp) n12325_0_0t2
private theorem n12325_0_0j3 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12325_0_0v (by simp) n12325_0_0t3
private theorem n12325_0_0j5 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12325_0_0v (by simp) n12325_0_0t5
private theorem n12325_0_0j6 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12325_0_0v (fun _ => activeSpan141) n12325_0_0t6
private theorem n12325_0_0j7 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12325_0_0v (by simp) n12325_0_0t7
private theorem n12325_0_0j8 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12325_0_0v (by simp) n12325_0_0t8
private theorem n12325_0_0j9 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12325_0_0v (by simp) n12325_0_0t9
private theorem n12325_0_0j4 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12325_valid endpointValue12326_valid endpointPass12325_4
private theorem n12325_0_0j10 : SpanFeatureComponent (atomOwner ⟨12325,by decide⟩) 141 (⟨147986299,209715200,by decide,by decide⟩ : ℚ) (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12325_valid endpointValue12326_valid endpointPass12325_10
theorem atomReplay12325 : Numerics.SpanFeatureBounds (atomOwner ⟨12325,by decide⟩) (atomSpan ⟨12325,by decide⟩) (atomLeft ⟨12325,by decide⟩) (atomRight ⟨12325,by decide⟩) := by
  have hs : atomSpan ⟨12325,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12325,by decide⟩ = (⟨147986299,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12325,by decide⟩ = (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12325_0_0j0
  · exact n12325_0_0j1
  · exact n12325_0_0j2
  · exact n12325_0_0j3
  · exact n12325_0_0j4
  · exact n12325_0_0j5
  · exact n12325_0_0j6
  · exact n12325_0_0j7
  · exact n12325_0_0j8
  · exact n12325_0_0j9
  · exact n12325_0_0j10
private theorem n12326_0_0j0 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12326_0_0v (by simp) n12326_0_0t0
private theorem n12326_0_0j1 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12326_0_0v (by simp) n12326_0_0t1
private theorem n12326_0_0j2 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12326_0_0v (by simp) n12326_0_0t2
private theorem n12326_0_0j3 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12326_0_0v (by simp) n12326_0_0t3
private theorem n12326_0_0j5 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12326_0_0v (by simp) n12326_0_0t5
private theorem n12326_0_0j6 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12326_0_0v (fun _ => activeSpan141) n12326_0_0t6
private theorem n12326_0_0j7 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12326_0_0v (by simp) n12326_0_0t7
private theorem n12326_0_0j8 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12326_0_0v (by simp) n12326_0_0t8
private theorem n12326_0_0j9 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12326_0_0v (by simp) n12326_0_0t9
private theorem n12326_0_0j4 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12326_valid endpointValue12327_valid endpointPass12326_4
private theorem n12326_0_0j10 : SpanFeatureComponent (atomOwner ⟨12326,by decide⟩) 141 (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) (⟨7804117,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12326_valid endpointValue12327_valid endpointPass12326_10
theorem atomReplay12326 : Numerics.SpanFeatureBounds (atomOwner ⟨12326,by decide⟩) (atomSpan ⟨12326,by decide⟩) (atomLeft ⟨12326,by decide⟩) (atomRight ⟨12326,by decide⟩) := by
  have hs : atomSpan ⟨12326,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12326,by decide⟩ = (⟨31965351281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12326,by decide⟩ = (⟨7804117,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12326_0_0j0
  · exact n12326_0_0j1
  · exact n12326_0_0j2
  · exact n12326_0_0j3
  · exact n12326_0_0j4
  · exact n12326_0_0j5
  · exact n12326_0_0j6
  · exact n12326_0_0j7
  · exact n12326_0_0j8
  · exact n12326_0_0j9
  · exact n12326_0_0j10
private theorem n12327_0_0j0 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12327_0_0v (by simp) n12327_0_0t0
private theorem n12327_0_0j1 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12327_0_0v (by simp) n12327_0_0t1
private theorem n12327_0_0j2 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12327_0_0v (by simp) n12327_0_0t2
private theorem n12327_0_0j3 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12327_0_0v (by simp) n12327_0_0t3
private theorem n12327_0_0j5 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12327_0_0v (by simp) n12327_0_0t5
private theorem n12327_0_0j6 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12327_0_0v (fun _ => activeSpan141) n12327_0_0t6
private theorem n12327_0_0j7 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12327_0_0v (by simp) n12327_0_0t7
private theorem n12327_0_0j8 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12327_0_0v (by simp) n12327_0_0t8
private theorem n12327_0_0j9 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12327_0_0v (by simp) n12327_0_0t9
private theorem n12327_0_0j4 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12327_valid endpointValue12328_valid endpointPass12327_4
private theorem n12327_0_0j10 : SpanFeatureComponent (atomOwner ⟨12327,by decide⟩) 141 (⟨7804117,11059200,by decide,by decide⟩ : ℚ) (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12327_valid endpointValue12328_valid endpointPass12327_10
theorem atomReplay12327 : Numerics.SpanFeatureBounds (atomOwner ⟨12327,by decide⟩) (atomSpan ⟨12327,by decide⟩) (atomLeft ⟨12327,by decide⟩) (atomRight ⟨12327,by decide⟩) := by
  have hs : atomSpan ⟨12327,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12327,by decide⟩ = (⟨7804117,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12327,by decide⟩ = (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12327_0_0j0
  · exact n12327_0_0j1
  · exact n12327_0_0j2
  · exact n12327_0_0j3
  · exact n12327_0_0j4
  · exact n12327_0_0j5
  · exact n12327_0_0j6
  · exact n12327_0_0j7
  · exact n12327_0_0j8
  · exact n12327_0_0j9
  · exact n12327_0_0j10
private theorem n12328_0_0j0 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12328_0_0v (by simp) n12328_0_0t0
private theorem n12328_0_0j1 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12328_0_0v (by simp) n12328_0_0t1
private theorem n12328_0_0j2 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12328_0_0v (by simp) n12328_0_0t2
private theorem n12328_0_0j3 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12328_0_0v (by simp) n12328_0_0t3
private theorem n12328_0_0j5 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12328_0_0v (by simp) n12328_0_0t5
private theorem n12328_0_0j6 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12328_0_0v (fun _ => activeSpan141) n12328_0_0t6
private theorem n12328_0_0j7 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12328_0_0v (by simp) n12328_0_0t7
private theorem n12328_0_0j8 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12328_0_0v (by simp) n12328_0_0t8
private theorem n12328_0_0j9 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12328_0_0v (by simp) n12328_0_0t9
private theorem n12328_0_0j4 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12328_valid endpointValue12329_valid endpointPass12328_4
private theorem n12328_0_0j10 : SpanFeatureComponent (atomOwner ⟨12328,by decide⟩) 141 (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12328_valid endpointValue12329_valid endpointPass12328_10
theorem atomReplay12328 : Numerics.SpanFeatureBounds (atomOwner ⟨12328,by decide⟩) (atomSpan ⟨12328,by decide⟩) (atomLeft ⟨12328,by decide⟩) (atomRight ⟨12328,by decide⟩) := by
  have hs : atomSpan ⟨12328,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12328,by decide⟩ = (⟨1183925053,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12328,by decide⟩ = (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12328_0_0j0
  · exact n12328_0_0j1
  · exact n12328_0_0j2
  · exact n12328_0_0j3
  · exact n12328_0_0j4
  · exact n12328_0_0j5
  · exact n12328_0_0j6
  · exact n12328_0_0j7
  · exact n12328_0_0j8
  · exact n12328_0_0j9
  · exact n12328_0_0j10
private theorem n12329_0_0j0 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12329_0_0v (by simp) n12329_0_0t0
private theorem n12329_0_0j1 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12329_0_0v (by simp) n12329_0_0t1
private theorem n12329_0_0j2 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12329_0_0v (by simp) n12329_0_0t2
private theorem n12329_0_0j3 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12329_0_0v (by simp) n12329_0_0t3
private theorem n12329_0_0j5 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12329_0_0v (by simp) n12329_0_0t5
private theorem n12329_0_0j6 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12329_0_0v (fun _ => activeSpan141) n12329_0_0t6
private theorem n12329_0_0j7 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12329_0_0v (by simp) n12329_0_0t7
private theorem n12329_0_0j8 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12329_0_0v (by simp) n12329_0_0t8
private theorem n12329_0_0j9 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12329_0_0v (by simp) n12329_0_0t9
private theorem n12329_0_0j4 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12329_valid endpointValue12330_valid endpointPass12329_4
private theorem n12329_0_0j10 : SpanFeatureComponent (atomOwner ⟨12329,by decide⟩) 141 (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12329_valid endpointValue12330_valid endpointPass12329_10
theorem atomReplay12329 : Numerics.SpanFeatureBounds (atomOwner ⟨12329,by decide⟩) (atomSpan ⟨12329,by decide⟩) (atomLeft ⟨12329,by decide⟩) (atomRight ⟨12329,by decide⟩) := by
  have hs : atomSpan ⟨12329,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12329,by decide⟩ = (⟨3995786359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12329,by decide⟩ = (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12329_0_0j0
  · exact n12329_0_0j1
  · exact n12329_0_0j2
  · exact n12329_0_0j3
  · exact n12329_0_0j4
  · exact n12329_0_0j5
  · exact n12329_0_0j6
  · exact n12329_0_0j7
  · exact n12329_0_0j8
  · exact n12329_0_0j9
  · exact n12329_0_0j10
private theorem n12330_0_0j0 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12330_0_0v (by simp) n12330_0_0t0
private theorem n12330_0_0j1 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12330_0_0v (by simp) n12330_0_0t1
private theorem n12330_0_0j2 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12330_0_0v (by simp) n12330_0_0t2
private theorem n12330_0_0j3 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12330_0_0v (by simp) n12330_0_0t3
private theorem n12330_0_0j5 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12330_0_0v (by simp) n12330_0_0t5
private theorem n12330_0_0j6 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12330_0_0v (fun _ => activeSpan141) n12330_0_0t6
private theorem n12330_0_0j7 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12330_0_0v (by simp) n12330_0_0t7
private theorem n12330_0_0j8 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12330_0_0v (by simp) n12330_0_0t8
private theorem n12330_0_0j9 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12330_0_0v (by simp) n12330_0_0t9
private theorem n12330_0_0j4 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12330_valid endpointValue12331_valid endpointPass12330_4
private theorem n12330_0_0j10 : SpanFeatureComponent (atomOwner ⟨12330,by decide⟩) 141 (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) (⟨18499377,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12330_valid endpointValue12331_valid endpointPass12330_10
theorem atomReplay12330 : Numerics.SpanFeatureBounds (atomOwner ⟨12330,by decide⟩) (atomSpan ⟨12330,by decide⟩) (atomLeft ⟨12330,by decide⟩) (atomRight ⟨12330,by decide⟩) := by
  have hs : atomSpan ⟨12330,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12330,by decide⟩ = (⟨31966606549,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12330,by decide⟩ = (⟨18499377,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12330_0_0j0
  · exact n12330_0_0j1
  · exact n12330_0_0j2
  · exact n12330_0_0j3
  · exact n12330_0_0j4
  · exact n12330_0_0j5
  · exact n12330_0_0j6
  · exact n12330_0_0j7
  · exact n12330_0_0j8
  · exact n12330_0_0j9
  · exact n12330_0_0j10
private theorem n12331_0_0j0 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12331_0_0v (by simp) n12331_0_0t0
private theorem n12331_0_0j1 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12331_0_0v (by simp) n12331_0_0t1
private theorem n12331_0_0j2 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12331_0_0v (by simp) n12331_0_0t2
private theorem n12331_0_0j3 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12331_0_0v (by simp) n12331_0_0t3
private theorem n12331_0_0j5 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12331_0_0v (by simp) n12331_0_0t5
private theorem n12331_0_0j6 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12331_0_0v (fun _ => activeSpan141) n12331_0_0t6
private theorem n12331_0_0j7 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12331_0_0v (by simp) n12331_0_0t7
private theorem n12331_0_0j8 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12331_0_0v (by simp) n12331_0_0t8
private theorem n12331_0_0j9 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12331_0_0v (by simp) n12331_0_0t9
private theorem n12331_0_0j4 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12331_valid endpointValue12332_valid endpointPass12331_4
private theorem n12331_0_0j10 : SpanFeatureComponent (atomOwner ⟨12331,by decide⟩) 141 (⟨18499377,26214400,by decide,by decide⟩ : ℚ) (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12331_valid endpointValue12332_valid endpointPass12331_10
theorem atomReplay12331 : Numerics.SpanFeatureBounds (atomOwner ⟨12331,by decide⟩) (atomSpan ⟨12331,by decide⟩) (atomLeft ⟨12331,by decide⟩) (atomRight ⟨12331,by decide⟩) := by
  have hs : atomSpan ⟨12331,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12331,by decide⟩ = (⟨18499377,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12331,by decide⟩ = (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12331_0_0j0
  · exact n12331_0_0j1
  · exact n12331_0_0j2
  · exact n12331_0_0j3
  · exact n12331_0_0j4
  · exact n12331_0_0j5
  · exact n12331_0_0j6
  · exact n12331_0_0j7
  · exact n12331_0_0j8
  · exact n12331_0_0j9
  · exact n12331_0_0j10
private theorem n12332_0_0j0 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12332_0_0v (by simp) n12332_0_0t0
private theorem n12332_0_0j1 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12332_0_0v (by simp) n12332_0_0t1
private theorem n12332_0_0j2 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12332_0_0v (by simp) n12332_0_0t2
private theorem n12332_0_0j3 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12332_0_0v (by simp) n12332_0_0t3
private theorem n12332_0_0j5 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12332_0_0v (by simp) n12332_0_0t5
private theorem n12332_0_0j6 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12332_0_0v (fun _ => activeSpan141) n12332_0_0t6
private theorem n12332_0_0j7 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12332_0_0v (by simp) n12332_0_0t7
private theorem n12332_0_0j8 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12332_0_0v (by simp) n12332_0_0t8
private theorem n12332_0_0j9 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12332_0_0v (by simp) n12332_0_0t9
private theorem n12332_0_0j4 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12332_valid endpointValue12333_valid endpointPass12332_4
private theorem n12332_0_0j10 : SpanFeatureComponent (atomOwner ⟨12332,by decide⟩) 141 (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12332_valid endpointValue12333_valid endpointPass12332_10
theorem atomReplay12332 : Numerics.SpanFeatureBounds (atomOwner ⟨12332,by decide⟩) (atomSpan ⟨12332,by decide⟩) (atomLeft ⟨12332,by decide⟩) (atomRight ⟨12332,by decide⟩) := by
  have hs : atomSpan ⟨12332,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12332,by decide⟩ = (⟨31967241587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12332,by decide⟩ = (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12332_0_0j0
  · exact n12332_0_0j1
  · exact n12332_0_0j2
  · exact n12332_0_0j3
  · exact n12332_0_0j4
  · exact n12332_0_0j5
  · exact n12332_0_0j6
  · exact n12332_0_0j7
  · exact n12332_0_0j8
  · exact n12332_0_0j9
  · exact n12332_0_0j10
private theorem n12333_0_0j0 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12333_0_0v (by simp) n12333_0_0t0
private theorem n12333_0_0j1 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12333_0_0v (by simp) n12333_0_0t1
private theorem n12333_0_0j2 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12333_0_0v (by simp) n12333_0_0t2
private theorem n12333_0_0j3 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12333_0_0v (by simp) n12333_0_0t3
private theorem n12333_0_0j5 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12333_0_0v (by simp) n12333_0_0t5
private theorem n12333_0_0j6 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12333_0_0v (fun _ => activeSpan141) n12333_0_0t6
private theorem n12333_0_0j7 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12333_0_0v (by simp) n12333_0_0t7
private theorem n12333_0_0j8 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12333_0_0v (by simp) n12333_0_0t8
private theorem n12333_0_0j9 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12333_0_0v (by simp) n12333_0_0t9
private theorem n12333_0_0j4 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12333_valid endpointValue12334_valid endpointPass12333_4
private theorem n12333_0_0j10 : SpanFeatureComponent (atomOwner ⟨12333,by decide⟩) 141 (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12333_valid endpointValue12334_valid endpointPass12333_10
theorem atomReplay12333 : Numerics.SpanFeatureBounds (atomOwner ⟨12333,by decide⟩) (atomSpan ⟨12333,by decide⟩) (atomLeft ⟨12333,by decide⟩) (atomRight ⟨12333,by decide⟩) := by
  have hs : atomSpan ⟨12333,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12333,by decide⟩ = (⟨3995945117,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12333,by decide⟩ = (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12333_0_0j0
  · exact n12333_0_0j1
  · exact n12333_0_0j2
  · exact n12333_0_0j3
  · exact n12333_0_0j4
  · exact n12333_0_0j5
  · exact n12333_0_0j6
  · exact n12333_0_0j7
  · exact n12333_0_0j8
  · exact n12333_0_0j9
  · exact n12333_0_0j10
private theorem n12334_0_0j0 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12334_0_0v (by simp) n12334_0_0t0
private theorem n12334_0_0j1 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12334_0_0v (by simp) n12334_0_0t1
private theorem n12334_0_0j2 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12334_0_0v (by simp) n12334_0_0t2
private theorem n12334_0_0j3 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12334_0_0v (by simp) n12334_0_0t3
private theorem n12334_0_0j5 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12334_0_0v (by simp) n12334_0_0t5
private theorem n12334_0_0j6 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12334_0_0v (fun _ => activeSpan141) n12334_0_0t6
private theorem n12334_0_0j7 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12334_0_0v (by simp) n12334_0_0t7
private theorem n12334_0_0j8 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12334_0_0v (by simp) n12334_0_0t8
private theorem n12334_0_0j9 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12334_0_0v (by simp) n12334_0_0t9
private theorem n12334_0_0j4 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12334_valid endpointValue12335_valid endpointPass12334_4
private theorem n12334_0_0j10 : SpanFeatureComponent (atomOwner ⟨12334,by decide⟩) 141 (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) (⟨62437897,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12334_valid endpointValue12335_valid endpointPass12334_10
theorem atomReplay12334 : Numerics.SpanFeatureBounds (atomOwner ⟨12334,by decide⟩) (atomSpan ⟨12334,by decide⟩) (atomLeft ⟨12334,by decide⟩) (atomRight ⟨12334,by decide⟩) := by
  have hs : atomSpan ⟨12334,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12334,by decide⟩ = (⟨1183995611,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12334,by decide⟩ = (⟨62437897,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12334_0_0j0
  · exact n12334_0_0j1
  · exact n12334_0_0j2
  · exact n12334_0_0j3
  · exact n12334_0_0j4
  · exact n12334_0_0j5
  · exact n12334_0_0j6
  · exact n12334_0_0j7
  · exact n12334_0_0j8
  · exact n12334_0_0j9
  · exact n12334_0_0j10
private theorem n12335_0_0j0 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12335_0_0v (by simp) n12335_0_0t0
private theorem n12335_0_0j1 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12335_0_0v (by simp) n12335_0_0t1
private theorem n12335_0_0j2 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12335_0_0v (by simp) n12335_0_0t2
private theorem n12335_0_0j3 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12335_0_0v (by simp) n12335_0_0t3
private theorem n12335_0_0j5 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12335_0_0v (by simp) n12335_0_0t5
private theorem n12335_0_0j6 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12335_0_0v (fun _ => activeSpan141) n12335_0_0t6
private theorem n12335_0_0j7 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12335_0_0v (by simp) n12335_0_0t7
private theorem n12335_0_0j8 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12335_0_0v (by simp) n12335_0_0t8
private theorem n12335_0_0j9 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12335_0_0v (by simp) n12335_0_0t9
private theorem n12335_0_0j4 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12335_valid endpointValue12336_valid endpointPass12335_4
private theorem n12335_0_0j10 : SpanFeatureComponent (atomOwner ⟨12335,by decide⟩) 141 (⟨62437897,88473600,by decide,by decide⟩ : ℚ) (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12335_valid endpointValue12336_valid endpointPass12335_10
theorem atomReplay12335 : Numerics.SpanFeatureBounds (atomOwner ⟨12335,by decide⟩) (atomSpan ⟨12335,by decide⟩) (atomLeft ⟨12335,by decide⟩) (atomRight ⟨12335,by decide⟩) := by
  have hs : atomSpan ⟨12335,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12335,by decide⟩ = (⟨62437897,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12335,by decide⟩ = (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12335_0_0j0
  · exact n12335_0_0j1
  · exact n12335_0_0j2
  · exact n12335_0_0j3
  · exact n12335_0_0j4
  · exact n12335_0_0j5
  · exact n12335_0_0j6
  · exact n12335_0_0j7
  · exact n12335_0_0j8
  · exact n12335_0_0j9
  · exact n12335_0_0j10
private theorem n12336_0_0j0 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12336_0_0v (by simp) n12336_0_0t0
private theorem n12336_0_0j1 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12336_0_0v (by simp) n12336_0_0t1
private theorem n12336_0_0j2 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12336_0_0v (by simp) n12336_0_0t2
private theorem n12336_0_0j3 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12336_0_0v (by simp) n12336_0_0t3
private theorem n12336_0_0j5 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12336_0_0v (by simp) n12336_0_0t5
private theorem n12336_0_0j6 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12336_0_0v (fun _ => activeSpan141) n12336_0_0t6
private theorem n12336_0_0j7 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12336_0_0v (by simp) n12336_0_0t7
private theorem n12336_0_0j8 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12336_0_0v (by simp) n12336_0_0t8
private theorem n12336_0_0j9 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12336_0_0v (by simp) n12336_0_0t9
private theorem n12336_0_0j4 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12336_valid endpointValue12337_valid endpointPass12336_4
private theorem n12336_0_0j10 : SpanFeatureComponent (atomOwner ⟨12336,by decide⟩) 141 (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) (⟨148003937,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12336_valid endpointValue12337_valid endpointPass12336_10
theorem atomReplay12336 : Numerics.SpanFeatureBounds (atomOwner ⟨12336,by decide⟩) (atomSpan ⟨12336,by decide⟩) (atomLeft ⟨12336,by decide⟩) (atomRight ⟨12336,by decide⟩) := by
  have hs : atomSpan ⟨12336,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12336,by decide⟩ = (⟨31968526231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12336,by decide⟩ = (⟨148003937,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12336_0_0j0
  · exact n12336_0_0j1
  · exact n12336_0_0j2
  · exact n12336_0_0j3
  · exact n12336_0_0j4
  · exact n12336_0_0j5
  · exact n12336_0_0j6
  · exact n12336_0_0j7
  · exact n12336_0_0j8
  · exact n12336_0_0j9
  · exact n12336_0_0j10
private theorem n12337_0_0j0 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12337_0_0v (by simp) n12337_0_0t0
private theorem n12337_0_0j1 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12337_0_0v (by simp) n12337_0_0t1
private theorem n12337_0_0j2 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12337_0_0v (by simp) n12337_0_0t2
private theorem n12337_0_0j3 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12337_0_0v (by simp) n12337_0_0t3
private theorem n12337_0_0j5 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12337_0_0v (by simp) n12337_0_0t5
private theorem n12337_0_0j6 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12337_0_0v (fun _ => activeSpan141) n12337_0_0t6
private theorem n12337_0_0j7 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12337_0_0v (by simp) n12337_0_0t7
private theorem n12337_0_0j8 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12337_0_0v (by simp) n12337_0_0t8
private theorem n12337_0_0j9 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12337_0_0v (by simp) n12337_0_0t9
private theorem n12337_0_0j4 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12337_valid endpointValue12338_valid endpointPass12337_4
private theorem n12337_0_0j10 : SpanFeatureComponent (atomOwner ⟨12337,by decide⟩) 141 (⟨148003937,209715200,by decide,by decide⟩ : ℚ) (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12337_valid endpointValue12338_valid endpointPass12337_10
theorem atomReplay12337 : Numerics.SpanFeatureBounds (atomOwner ⟨12337,by decide⟩) (atomSpan ⟨12337,by decide⟩) (atomLeft ⟨12337,by decide⟩) (atomRight ⟨12337,by decide⟩) := by
  have hs : atomSpan ⟨12337,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12337,by decide⟩ = (⟨148003937,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12337,by decide⟩ = (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12337_0_0j0
  · exact n12337_0_0j1
  · exact n12337_0_0j2
  · exact n12337_0_0j3
  · exact n12337_0_0j4
  · exact n12337_0_0j5
  · exact n12337_0_0j6
  · exact n12337_0_0j7
  · exact n12337_0_0j8
  · exact n12337_0_0j9
  · exact n12337_0_0j10
private theorem n12338_0_0j0 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12338_0_0v (by simp) n12338_0_0t0
private theorem n12338_0_0j1 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12338_0_0v (by simp) n12338_0_0t1
private theorem n12338_0_0j2 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12338_0_0v (by simp) n12338_0_0t2
private theorem n12338_0_0j3 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12338_0_0v (by simp) n12338_0_0t3
private theorem n12338_0_0j5 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12338_0_0v (by simp) n12338_0_0t5
private theorem n12338_0_0j6 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12338_0_0v (fun _ => activeSpan141) n12338_0_0t6
private theorem n12338_0_0j7 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12338_0_0v (by simp) n12338_0_0t7
private theorem n12338_0_0j8 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12338_0_0v (by simp) n12338_0_0t8
private theorem n12338_0_0j9 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12338_0_0v (by simp) n12338_0_0t9
private theorem n12338_0_0j4 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12338_valid endpointValue12339_valid endpointPass12338_4
private theorem n12338_0_0j10 : SpanFeatureComponent (atomOwner ⟨12338,by decide⟩) 141 (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) (⟨499523473,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12338_valid endpointValue12339_valid endpointPass12338_10
theorem atomReplay12338 : Numerics.SpanFeatureBounds (atomOwner ⟨12338,by decide⟩) (atomSpan ⟨12338,by decide⟩) (atomLeft ⟨12338,by decide⟩) (atomRight ⟨12338,by decide⟩) := by
  have hs : atomSpan ⟨12338,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12338,by decide⟩ = (⟨31969175741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12338,by decide⟩ = (⟨499523473,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12338_0_0j0
  · exact n12338_0_0j1
  · exact n12338_0_0j2
  · exact n12338_0_0j3
  · exact n12338_0_0j4
  · exact n12338_0_0j5
  · exact n12338_0_0j6
  · exact n12338_0_0j7
  · exact n12338_0_0j8
  · exact n12338_0_0j9
  · exact n12338_0_0j10
private theorem n12339_0_0j0 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12339_0_0v (by simp) n12339_0_0t0
private theorem n12339_0_0j1 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12339_0_0v (by simp) n12339_0_0t1
private theorem n12339_0_0j2 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12339_0_0v (by simp) n12339_0_0t2
private theorem n12339_0_0j3 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12339_0_0v (by simp) n12339_0_0t3
private theorem n12339_0_0j5 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12339_0_0v (by simp) n12339_0_0t5
private theorem n12339_0_0j6 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12339_0_0v (fun _ => activeSpan141) n12339_0_0t6
private theorem n12339_0_0j7 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12339_0_0v (by simp) n12339_0_0t7
private theorem n12339_0_0j8 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12339_0_0v (by simp) n12339_0_0t8
private theorem n12339_0_0j9 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12339_0_0v (by simp) n12339_0_0t9
private theorem n12339_0_0j4 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12339_valid endpointValue12340_valid endpointPass12339_4
private theorem n12339_0_0j10 : SpanFeatureComponent (atomOwner ⟨12339,by decide⟩) 141 (⟨499523473,707788800,by decide,by decide⟩ : ℚ) (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12339_valid endpointValue12340_valid endpointPass12339_10
theorem atomReplay12339 : Numerics.SpanFeatureBounds (atomOwner ⟨12339,by decide⟩) (atomSpan ⟨12339,by decide⟩) (atomLeft ⟨12339,by decide⟩) (atomRight ⟨12339,by decide⟩) := by
  have hs : atomSpan ⟨12339,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12339,by decide⟩ = (⟨499523473,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12339,by decide⟩ = (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12339_0_0j0
  · exact n12339_0_0j1
  · exact n12339_0_0j2
  · exact n12339_0_0j3
  · exact n12339_0_0j4
  · exact n12339_0_0j5
  · exact n12339_0_0j6
  · exact n12339_0_0j7
  · exact n12339_0_0j8
  · exact n12339_0_0j9
  · exact n12339_0_0j10
private theorem n12340_0_0j0 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12340_0_0v (by simp) n12340_0_0t0
private theorem n12340_0_0j1 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12340_0_0v (by simp) n12340_0_0t1
private theorem n12340_0_0j2 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12340_0_0v (by simp) n12340_0_0t2
private theorem n12340_0_0j3 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12340_0_0v (by simp) n12340_0_0t3
private theorem n12340_0_0j5 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12340_0_0v (by simp) n12340_0_0t5
private theorem n12340_0_0j6 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12340_0_0v (fun _ => activeSpan141) n12340_0_0t6
private theorem n12340_0_0j7 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12340_0_0v (by simp) n12340_0_0t7
private theorem n12340_0_0j8 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12340_0_0v (by simp) n12340_0_0t8
private theorem n12340_0_0j9 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12340_0_0v (by simp) n12340_0_0t9
private theorem n12340_0_0j4 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12340_valid endpointValue12341_valid endpointPass12340_4
private theorem n12340_0_0j10 : SpanFeatureComponent (atomOwner ⟨12340,by decide⟩) 141 (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12340_valid endpointValue12341_valid endpointPass12340_10
theorem atomReplay12340 : Numerics.SpanFeatureBounds (atomOwner ⟨12340,by decide⟩) (atomSpan ⟨12340,by decide⟩) (atomLeft ⟨12340,by decide⟩) (atomRight ⟨12340,by decide⟩) := by
  have hs : atomSpan ⟨12340,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12340,by decide⟩ = (⟨1184067777,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12340,by decide⟩ = (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12340_0_0j0
  · exact n12340_0_0j1
  · exact n12340_0_0j2
  · exact n12340_0_0j3
  · exact n12340_0_0j4
  · exact n12340_0_0j5
  · exact n12340_0_0j6
  · exact n12340_0_0j7
  · exact n12340_0_0j8
  · exact n12340_0_0j9
  · exact n12340_0_0j10
private theorem n12341_0_0j0 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12341_0_0v (by simp) n12341_0_0t0
private theorem n12341_0_0j1 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12341_0_0v (by simp) n12341_0_0t1
private theorem n12341_0_0j2 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12341_0_0v (by simp) n12341_0_0t2
private theorem n12341_0_0j3 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12341_0_0v (by simp) n12341_0_0t3
private theorem n12341_0_0j5 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12341_0_0v (by simp) n12341_0_0t5
private theorem n12341_0_0j6 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12341_0_0v (fun _ => activeSpan141) n12341_0_0t6
private theorem n12341_0_0j7 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12341_0_0v (by simp) n12341_0_0t7
private theorem n12341_0_0j8 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12341_0_0v (by simp) n12341_0_0t8
private theorem n12341_0_0j9 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12341_0_0v (by simp) n12341_0_0t9
private theorem n12341_0_0j4 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12341_valid endpointValue12342_valid endpointPass12341_4
private theorem n12341_0_0j10 : SpanFeatureComponent (atomOwner ⟨12341,by decide⟩) 141 (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12341_valid endpointValue12342_valid endpointPass12341_10
theorem atomReplay12341 : Numerics.SpanFeatureBounds (atomOwner ⟨12341,by decide⟩) (atomSpan ⟨12341,by decide⟩) (atomLeft ⟨12341,by decide⟩) (atomRight ⟨12341,by decide⟩) := by
  have hs : atomSpan ⟨12341,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12341,by decide⟩ = (⟨3996269857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12341,by decide⟩ = (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12341_0_0j0
  · exact n12341_0_0j1
  · exact n12341_0_0j2
  · exact n12341_0_0j3
  · exact n12341_0_0j4
  · exact n12341_0_0j5
  · exact n12341_0_0j6
  · exact n12341_0_0j7
  · exact n12341_0_0j8
  · exact n12341_0_0j9
  · exact n12341_0_0j10
private theorem n12342_0_0j0 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12342_0_0v (by simp) n12342_0_0t0
private theorem n12342_0_0j1 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12342_0_0v (by simp) n12342_0_0t1
private theorem n12342_0_0j2 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12342_0_0v (by simp) n12342_0_0t2
private theorem n12342_0_0j3 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12342_0_0v (by simp) n12342_0_0t3
private theorem n12342_0_0j5 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12342_0_0v (by simp) n12342_0_0t5
private theorem n12342_0_0j6 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12342_0_0v (fun _ => activeSpan141) n12342_0_0t6
private theorem n12342_0_0j7 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12342_0_0v (by simp) n12342_0_0t7
private theorem n12342_0_0j8 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12342_0_0v (by simp) n12342_0_0t8
private theorem n12342_0_0j9 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12342_0_0v (by simp) n12342_0_0t9
private theorem n12342_0_0j4 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12342_valid endpointValue12343_valid endpointPass12342_4
private theorem n12342_0_0j10 : SpanFeatureComponent (atomOwner ⟨12342,by decide⟩) 141 (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) (⟨4517,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12342_valid endpointValue12343_valid endpointPass12342_10
theorem atomReplay12342 : Numerics.SpanFeatureBounds (atomOwner ⟨12342,by decide⟩) (atomSpan ⟨12342,by decide⟩) (atomLeft ⟨12342,by decide⟩) (atomRight ⟨12342,by decide⟩) := by
  have hs : atomSpan ⟨12342,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12342,by decide⟩ = (⟨31970488897,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12342,by decide⟩ = (⟨4517,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12342_0_0j0
  · exact n12342_0_0j1
  · exact n12342_0_0j2
  · exact n12342_0_0j3
  · exact n12342_0_0j4
  · exact n12342_0_0j5
  · exact n12342_0_0j6
  · exact n12342_0_0j7
  · exact n12342_0_0j8
  · exact n12342_0_0j9
  · exact n12342_0_0j10
private theorem n12343_0_0j0 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12343_0_0v (by simp) n12343_0_0t0
private theorem n12343_0_0j1 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12343_0_0v (by simp) n12343_0_0t1
private theorem n12343_0_0j2 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12343_0_0v (by simp) n12343_0_0t2
private theorem n12343_0_0j3 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12343_0_0v (by simp) n12343_0_0t3
private theorem n12343_0_0j5 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12343_0_0v (by simp) n12343_0_0t5
private theorem n12343_0_0j6 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12343_0_0v (fun _ => activeSpan141) n12343_0_0t6
private theorem n12343_0_0j7 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12343_0_0v (by simp) n12343_0_0t7
private theorem n12343_0_0j8 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12343_0_0v (by simp) n12343_0_0t8
private theorem n12343_0_0j9 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12343_0_0v (by simp) n12343_0_0t9
private theorem n12343_0_0j4 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12343_valid endpointValue12344_valid endpointPass12343_4
private theorem n12343_0_0j10 : SpanFeatureComponent (atomOwner ⟨12343,by decide⟩) 141 (⟨4517,6400,by decide,by decide⟩ : ℚ) (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12343_valid endpointValue12344_valid endpointPass12343_10
theorem atomReplay12343 : Numerics.SpanFeatureBounds (atomOwner ⟨12343,by decide⟩) (atomSpan ⟨12343,by decide⟩) (atomLeft ⟨12343,by decide⟩) (atomRight ⟨12343,by decide⟩) := by
  have hs : atomSpan ⟨12343,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12343,by decide⟩ = (⟨4517,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12343,by decide⟩ = (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12343_0_0j0
  · exact n12343_0_0j1
  · exact n12343_0_0j2
  · exact n12343_0_0j3
  · exact n12343_0_0j4
  · exact n12343_0_0j5
  · exact n12343_0_0j6
  · exact n12343_0_0j7
  · exact n12343_0_0j8
  · exact n12343_0_0j9
  · exact n12343_0_0j10
private theorem n12344_0_0j0 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12344_0_0v (by simp) n12344_0_0t0
private theorem n12344_0_0j1 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12344_0_0v (by simp) n12344_0_0t1
private theorem n12344_0_0j2 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12344_0_0v (by simp) n12344_0_0t2
private theorem n12344_0_0j3 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12344_0_0v (by simp) n12344_0_0t3
private theorem n12344_0_0j5 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12344_0_0v (by simp) n12344_0_0t5
private theorem n12344_0_0j6 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12344_0_0v (fun _ => activeSpan141) n12344_0_0t6
private theorem n12344_0_0j7 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12344_0_0v (by simp) n12344_0_0t7
private theorem n12344_0_0j8 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12344_0_0v (by simp) n12344_0_0t8
private theorem n12344_0_0j9 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12344_0_0v (by simp) n12344_0_0t9
private theorem n12344_0_0j4 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12344_valid endpointValue12345_valid endpointPass12344_4
private theorem n12344_0_0j10 : SpanFeatureComponent (atomOwner ⟨12344,by decide⟩) 141 (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12344_valid endpointValue12345_valid endpointPass12344_10
theorem atomReplay12344 : Numerics.SpanFeatureBounds (atomOwner ⟨12344,by decide⟩) (atomSpan ⟨12344,by decide⟩) (atomLeft ⟨12344,by decide⟩) (atomRight ⟨12344,by decide⟩) := by
  have hs : atomSpan ⟨12344,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12344,by decide⟩ = (⟨31971152447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12344,by decide⟩ = (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12344_0_0j0
  · exact n12344_0_0j1
  · exact n12344_0_0j2
  · exact n12344_0_0j3
  · exact n12344_0_0j4
  · exact n12344_0_0j5
  · exact n12344_0_0j6
  · exact n12344_0_0j7
  · exact n12344_0_0j8
  · exact n12344_0_0j9
  · exact n12344_0_0j10
private theorem n12345_0_0j0 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12345_0_0v (by simp) n12345_0_0t0
private theorem n12345_0_0j1 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12345_0_0v (by simp) n12345_0_0t1
private theorem n12345_0_0j2 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12345_0_0v (by simp) n12345_0_0t2
private theorem n12345_0_0j3 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12345_0_0v (by simp) n12345_0_0t3
private theorem n12345_0_0j5 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12345_0_0v (by simp) n12345_0_0t5
private theorem n12345_0_0j6 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12345_0_0v (fun _ => activeSpan141) n12345_0_0t6
private theorem n12345_0_0j7 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12345_0_0v (by simp) n12345_0_0t7
private theorem n12345_0_0j8 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12345_0_0v (by simp) n12345_0_0t8
private theorem n12345_0_0j9 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12345_0_0v (by simp) n12345_0_0t9
private theorem n12345_0_0j4 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12345_valid endpointValue12346_valid endpointPass12345_4
private theorem n12345_0_0j10 : SpanFeatureComponent (atomOwner ⟨12345,by decide⟩) 141 (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12345_valid endpointValue12346_valid endpointPass12345_10
theorem atomReplay12345 : Numerics.SpanFeatureBounds (atomOwner ⟨12345,by decide⟩) (atomSpan ⟨12345,by decide⟩) (atomLeft ⟨12345,by decide⟩) (atomRight ⟨12345,by decide⟩) := by
  have hs : atomSpan ⟨12345,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12345,by decide⟩ = (⟨3996435743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12345,by decide⟩ = (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12345_0_0j0
  · exact n12345_0_0j1
  · exact n12345_0_0j2
  · exact n12345_0_0j3
  · exact n12345_0_0j4
  · exact n12345_0_0j5
  · exact n12345_0_0j6
  · exact n12345_0_0j7
  · exact n12345_0_0j8
  · exact n12345_0_0j9
  · exact n12345_0_0j10
private theorem n12346_0_0j0 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12346_0_0v (by simp) n12346_0_0t0
private theorem n12346_0_0j1 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12346_0_0v (by simp) n12346_0_0t1
private theorem n12346_0_0j2 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12346_0_0v (by simp) n12346_0_0t2
private theorem n12346_0_0j3 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12346_0_0v (by simp) n12346_0_0t3
private theorem n12346_0_0j5 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12346_0_0v (by simp) n12346_0_0t5
private theorem n12346_0_0j6 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12346_0_0v (fun _ => activeSpan141) n12346_0_0t6
private theorem n12346_0_0j7 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12346_0_0v (by simp) n12346_0_0t7
private theorem n12346_0_0j8 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12346_0_0v (by simp) n12346_0_0t8
private theorem n12346_0_0j9 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12346_0_0v (by simp) n12346_0_0t9
private theorem n12346_0_0j4 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12346_valid endpointValue12347_valid endpointPass12346_4
private theorem n12346_0_0j10 : SpanFeatureComponent (atomOwner ⟨12346,by decide⟩) 141 (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) (⟨499564943,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12346_valid endpointValue12347_valid endpointPass12346_10
theorem atomReplay12346 : Numerics.SpanFeatureBounds (atomOwner ⟨12346,by decide⟩) (atomSpan ⟨12346,by decide⟩) (atomLeft ⟨12346,by decide⟩) (atomRight ⟨12346,by decide⟩) := by
  have hs : atomSpan ⟨12346,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12346,by decide⟩ = (⟨1184141503,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12346,by decide⟩ = (⟨499564943,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12346_0_0j0
  · exact n12346_0_0j1
  · exact n12346_0_0j2
  · exact n12346_0_0j3
  · exact n12346_0_0j4
  · exact n12346_0_0j5
  · exact n12346_0_0j6
  · exact n12346_0_0j7
  · exact n12346_0_0j8
  · exact n12346_0_0j9
  · exact n12346_0_0j10
private theorem n12347_0_0j0 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12347_0_0v (by simp) n12347_0_0t0
private theorem n12347_0_0j1 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12347_0_0v (by simp) n12347_0_0t1
private theorem n12347_0_0j2 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12347_0_0v (by simp) n12347_0_0t2
private theorem n12347_0_0j3 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12347_0_0v (by simp) n12347_0_0t3
private theorem n12347_0_0j5 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12347_0_0v (by simp) n12347_0_0t5
private theorem n12347_0_0j6 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12347_0_0v (fun _ => activeSpan141) n12347_0_0t6
private theorem n12347_0_0j7 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12347_0_0v (by simp) n12347_0_0t7
private theorem n12347_0_0j8 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12347_0_0v (by simp) n12347_0_0t8
private theorem n12347_0_0j9 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12347_0_0v (by simp) n12347_0_0t9
private theorem n12347_0_0j4 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12347_valid endpointValue12348_valid endpointPass12347_4
private theorem n12347_0_0j10 : SpanFeatureComponent (atomOwner ⟨12347,by decide⟩) 141 (⟨499564943,707788800,by decide,by decide⟩ : ℚ) (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12347_valid endpointValue12348_valid endpointPass12347_10
theorem atomReplay12347 : Numerics.SpanFeatureBounds (atomOwner ⟨12347,by decide⟩) (atomSpan ⟨12347,by decide⟩) (atomLeft ⟨12347,by decide⟩) (atomRight ⟨12347,by decide⟩) := by
  have hs : atomSpan ⟨12347,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12347,by decide⟩ = (⟨499564943,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12347,by decide⟩ = (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12347_0_0j0
  · exact n12347_0_0j1
  · exact n12347_0_0j2
  · exact n12347_0_0j3
  · exact n12347_0_0j4
  · exact n12347_0_0j5
  · exact n12347_0_0j6
  · exact n12347_0_0j7
  · exact n12347_0_0j8
  · exact n12347_0_0j9
  · exact n12347_0_0j10
private theorem n12348_0_0j0 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12348_0_0v (by simp) n12348_0_0t0
private theorem n12348_0_0j1 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12348_0_0v (by simp) n12348_0_0t1
private theorem n12348_0_0j2 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12348_0_0v (by simp) n12348_0_0t2
private theorem n12348_0_0j3 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12348_0_0v (by simp) n12348_0_0t3
private theorem n12348_0_0j5 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12348_0_0v (by simp) n12348_0_0t5
private theorem n12348_0_0j6 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12348_0_0v (fun _ => activeSpan141) n12348_0_0t6
private theorem n12348_0_0j7 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12348_0_0v (by simp) n12348_0_0t7
private theorem n12348_0_0j8 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12348_0_0v (by simp) n12348_0_0t8
private theorem n12348_0_0j9 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12348_0_0v (by simp) n12348_0_0t9
private theorem n12348_0_0j4 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12348_valid endpointValue12349_valid endpointPass12348_4
private theorem n12348_0_0j10 : SpanFeatureComponent (atomOwner ⟨12348,by decide⟩) 141 (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) (⟨148022367,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12348_valid endpointValue12349_valid endpointPass12348_10
theorem atomReplay12348 : Numerics.SpanFeatureBounds (atomOwner ⟨12348,by decide⟩) (atomSpan ⟨12348,by decide⟩) (atomLeft ⟨12348,by decide⟩) (atomRight ⟨12348,by decide⟩) := by
  have hs : atomSpan ⟨12348,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12348,by decide⟩ = (⟨31972493251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12348,by decide⟩ = (⟨148022367,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12348_0_0j0
  · exact n12348_0_0j1
  · exact n12348_0_0j2
  · exact n12348_0_0j3
  · exact n12348_0_0j4
  · exact n12348_0_0j5
  · exact n12348_0_0j6
  · exact n12348_0_0j7
  · exact n12348_0_0j8
  · exact n12348_0_0j9
  · exact n12348_0_0j10
private theorem n12349_0_0j0 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12349_0_0v (by simp) n12349_0_0t0
private theorem n12349_0_0j1 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12349_0_0v (by simp) n12349_0_0t1
private theorem n12349_0_0j2 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12349_0_0v (by simp) n12349_0_0t2
private theorem n12349_0_0j3 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12349_0_0v (by simp) n12349_0_0t3
private theorem n12349_0_0j5 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12349_0_0v (by simp) n12349_0_0t5
private theorem n12349_0_0j6 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12349_0_0v (fun _ => activeSpan141) n12349_0_0t6
private theorem n12349_0_0j7 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12349_0_0v (by simp) n12349_0_0t7
private theorem n12349_0_0j8 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12349_0_0v (by simp) n12349_0_0t8
private theorem n12349_0_0j9 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12349_0_0v (by simp) n12349_0_0t9
private theorem n12349_0_0j4 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12349_valid endpointValue12350_valid endpointPass12349_4
private theorem n12349_0_0j10 : SpanFeatureComponent (atomOwner ⟨12349,by decide⟩) 141 (⟨148022367,209715200,by decide,by decide⟩ : ℚ) (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12349_valid endpointValue12350_valid endpointPass12349_10
theorem atomReplay12349 : Numerics.SpanFeatureBounds (atomOwner ⟨12349,by decide⟩) (atomSpan ⟨12349,by decide⟩) (atomLeft ⟨12349,by decide⟩) (atomRight ⟨12349,by decide⟩) := by
  have hs : atomSpan ⟨12349,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12349,by decide⟩ = (⟨148022367,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12349,by decide⟩ = (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12349_0_0j0
  · exact n12349_0_0j1
  · exact n12349_0_0j2
  · exact n12349_0_0j3
  · exact n12349_0_0j4
  · exact n12349_0_0j5
  · exact n12349_0_0j6
  · exact n12349_0_0j7
  · exact n12349_0_0j8
  · exact n12349_0_0j9
  · exact n12349_0_0j10
private theorem n12350_0_0j0 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12350_0_0v (by simp) n12350_0_0t0
private theorem n12350_0_0j1 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12350_0_0v (by simp) n12350_0_0t1
private theorem n12350_0_0j2 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12350_0_0v (by simp) n12350_0_0t2
private theorem n12350_0_0j3 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12350_0_0v (by simp) n12350_0_0t3
private theorem n12350_0_0j5 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12350_0_0v (by simp) n12350_0_0t5
private theorem n12350_0_0j6 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12350_0_0v (fun _ => activeSpan141) n12350_0_0t6
private theorem n12350_0_0j7 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12350_0_0v (by simp) n12350_0_0t7
private theorem n12350_0_0j8 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12350_0_0v (by simp) n12350_0_0t8
private theorem n12350_0_0j9 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12350_0_0v (by simp) n12350_0_0t9
private theorem n12350_0_0j4 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12350_valid endpointValue12351_valid endpointPass12350_4
private theorem n12350_0_0j10 : SpanFeatureComponent (atomOwner ⟨12350,by decide⟩) 141 (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) (⟨62448263,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12350_valid endpointValue12351_valid endpointPass12350_10
theorem atomReplay12350 : Numerics.SpanFeatureBounds (atomOwner ⟨12350,by decide⟩) (atomSpan ⟨12350,by decide⟩) (atomLeft ⟨12350,by decide⟩) (atomRight ⟨12350,by decide⟩) := by
  have hs : atomSpan ⟨12350,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12350,by decide⟩ = (⟨31973170409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12350,by decide⟩ = (⟨62448263,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12350_0_0j0
  · exact n12350_0_0j1
  · exact n12350_0_0j2
  · exact n12350_0_0j3
  · exact n12350_0_0j4
  · exact n12350_0_0j5
  · exact n12350_0_0j6
  · exact n12350_0_0j7
  · exact n12350_0_0j8
  · exact n12350_0_0j9
  · exact n12350_0_0j10
private theorem n12351_0_0j0 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12351_0_0v (by simp) n12351_0_0t0
private theorem n12351_0_0j1 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12351_0_0v (by simp) n12351_0_0t1
private theorem n12351_0_0j2 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12351_0_0v (by simp) n12351_0_0t2
private theorem n12351_0_0j3 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12351_0_0v (by simp) n12351_0_0t3
private theorem n12351_0_0j5 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12351_0_0v (by simp) n12351_0_0t5
private theorem n12351_0_0j6 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12351_0_0v (fun _ => activeSpan141) n12351_0_0t6
private theorem n12351_0_0j7 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12351_0_0v (by simp) n12351_0_0t7
private theorem n12351_0_0j8 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12351_0_0v (by simp) n12351_0_0t8
private theorem n12351_0_0j9 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12351_0_0v (by simp) n12351_0_0t9
private theorem n12351_0_0j4 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12351_valid endpointValue12352_valid endpointPass12351_4
private theorem n12351_0_0j10 : SpanFeatureComponent (atomOwner ⟨12351,by decide⟩) 141 (⟨62448263,88473600,by decide,by decide⟩ : ℚ) (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12351_valid endpointValue12352_valid endpointPass12351_10
theorem atomReplay12351 : Numerics.SpanFeatureBounds (atomOwner ⟨12351,by decide⟩) (atomSpan ⟨12351,by decide⟩) (atomLeft ⟨12351,by decide⟩) (atomRight ⟨12351,by decide⟩) := by
  have hs : atomSpan ⟨12351,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12351,by decide⟩ = (⟨62448263,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12351,by decide⟩ = (⟨1184216741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12351_0_0j0
  · exact n12351_0_0j1
  · exact n12351_0_0j2
  · exact n12351_0_0j3
  · exact n12351_0_0j4
  · exact n12351_0_0j5
  · exact n12351_0_0j6
  · exact n12351_0_0j7
  · exact n12351_0_0j8
  · exact n12351_0_0j9
  · exact n12351_0_0j10

theorem replayPart385 : CoversIndices AtomReplayed 12320 12352 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12320 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12320
  · intro h
    exact atomReplay12321
  · intro h
    exact atomReplay12322
  · intro h
    exact atomReplay12323
  · intro h
    exact atomReplay12324
  · intro h
    exact atomReplay12325
  · intro h
    exact atomReplay12326
  · intro h
    exact atomReplay12327
  · intro h
    exact atomReplay12328
  · intro h
    exact atomReplay12329
  · intro h
    exact atomReplay12330
  · intro h
    exact atomReplay12331
  · intro h
    exact atomReplay12332
  · intro h
    exact atomReplay12333
  · intro h
    exact atomReplay12334
  · intro h
    exact atomReplay12335
  · intro h
    exact atomReplay12336
  · intro h
    exact atomReplay12337
  · intro h
    exact atomReplay12338
  · intro h
    exact atomReplay12339
  · intro h
    exact atomReplay12340
  · intro h
    exact atomReplay12341
  · intro h
    exact atomReplay12342
  · intro h
    exact atomReplay12343
  · intro h
    exact atomReplay12344
  · intro h
    exact atomReplay12345
  · intro h
    exact atomReplay12346
  · intro h
    exact atomReplay12347
  · intro h
    exact atomReplay12348
  · intro h
    exact atomReplay12349
  · intro h
    exact atomReplay12350
  · intro h
    exact atomReplay12351
end Frankl.CertificateFeature
