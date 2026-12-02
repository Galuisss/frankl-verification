import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part390
import Frankl.CertificateFeatureReplay.Part388
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12480_0_0j0 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12480_0_0v (by simp) n12480_0_0t0
private theorem n12480_0_0j1 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12480_0_0v (by simp) n12480_0_0t1
private theorem n12480_0_0j2 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12480_0_0v (by simp) n12480_0_0t2
private theorem n12480_0_0j3 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12480_0_0v (by simp) n12480_0_0t3
private theorem n12480_0_0j5 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12480_0_0v (by simp) n12480_0_0t5
private theorem n12480_0_0j6 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12480_0_0v (fun _ => activeSpan141) n12480_0_0t6
private theorem n12480_0_0j7 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12480_0_0v (by simp) n12480_0_0t7
private theorem n12480_0_0j8 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12480_0_0v (by simp) n12480_0_0t8
private theorem n12480_0_0j9 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12480_0_0v (by simp) n12480_0_0t9
private theorem n12480_0_0j4 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12480_valid endpointValue12481_valid endpointPass12480_4
private theorem n12480_0_0j10 : SpanFeatureComponent (atomOwner ⟨12480,by decide⟩) 141 (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) (⟨500788223,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12480_valid endpointValue12481_valid endpointPass12480_10
theorem atomReplay12480 : Numerics.SpanFeatureBounds (atomOwner ⟨12480,by decide⟩) (atomSpan ⟨12480,by decide⟩) (atomLeft ⟨12480,by decide⟩) (atomRight ⟨12480,by decide⟩) := by
  have hs : atomSpan ⟨12480,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12480,by decide⟩ = (⟨4006195199,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12480,by decide⟩ = (⟨500788223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12480_0_0j0
  · exact n12480_0_0j1
  · exact n12480_0_0j2
  · exact n12480_0_0j3
  · exact n12480_0_0j4
  · exact n12480_0_0j5
  · exact n12480_0_0j6
  · exact n12480_0_0j7
  · exact n12480_0_0j8
  · exact n12480_0_0j9
  · exact n12480_0_0j10
private theorem n12481_0_0j0 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12481_0_0v (by simp) n12481_0_0t0
private theorem n12481_0_0j1 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12481_0_0v (by simp) n12481_0_0t1
private theorem n12481_0_0j2 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12481_0_0v (by simp) n12481_0_0t2
private theorem n12481_0_0j3 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12481_0_0v (by simp) n12481_0_0t3
private theorem n12481_0_0j5 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12481_0_0v (by simp) n12481_0_0t5
private theorem n12481_0_0j6 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12481_0_0v (fun _ => activeSpan141) n12481_0_0t6
private theorem n12481_0_0j7 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12481_0_0v (by simp) n12481_0_0t7
private theorem n12481_0_0j8 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12481_0_0v (by simp) n12481_0_0t8
private theorem n12481_0_0j9 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12481_0_0v (by simp) n12481_0_0t9
private theorem n12481_0_0j4 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12481_valid endpointValue12482_valid endpointPass12481_4
private theorem n12481_0_0j10 : SpanFeatureComponent (atomOwner ⟨12481,by decide⟩) 141 (⟨500788223,707788800,by decide,by decide⟩ : ℚ) (⟨148385791,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12481_valid endpointValue12482_valid endpointPass12481_10
theorem atomReplay12481 : Numerics.SpanFeatureBounds (atomOwner ⟨12481,by decide⟩) (atomSpan ⟨12481,by decide⟩) (atomLeft ⟨12481,by decide⟩) (atomRight ⟨12481,by decide⟩) := by
  have hs : atomSpan ⟨12481,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12481,by decide⟩ = (⟨500788223,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12481,by decide⟩ = (⟨148385791,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12481_0_0j0
  · exact n12481_0_0j1
  · exact n12481_0_0j2
  · exact n12481_0_0j3
  · exact n12481_0_0j4
  · exact n12481_0_0j5
  · exact n12481_0_0j6
  · exact n12481_0_0j7
  · exact n12481_0_0j8
  · exact n12481_0_0j9
  · exact n12481_0_0j10
private theorem n12482_0_0j0 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12482_0_0v (by simp) n12482_0_0t0
private theorem n12482_0_0j1 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12482_0_0v (by simp) n12482_0_0t1
private theorem n12482_0_0j2 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12482_0_0v (by simp) n12482_0_0t2
private theorem n12482_0_0j3 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12482_0_0v (by simp) n12482_0_0t3
private theorem n12482_0_0j5 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12482_0_0v (by simp) n12482_0_0t5
private theorem n12482_0_0j6 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12482_0_0v (fun _ => activeSpan141) n12482_0_0t6
private theorem n12482_0_0j7 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12482_0_0v (by simp) n12482_0_0t7
private theorem n12482_0_0j8 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12482_0_0v (by simp) n12482_0_0t8
private theorem n12482_0_0j9 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12482_0_0v (by simp) n12482_0_0t9
private theorem n12482_0_0j4 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12482_valid endpointValue12483_valid endpointPass12482_4
private theorem n12482_0_0j10 : SpanFeatureComponent (atomOwner ⟨12482,by decide⟩) 141 (⟨148385791,209715200,by decide,by decide⟩ : ℚ) (⟨62601983,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12482_valid endpointValue12483_valid endpointPass12482_10
theorem atomReplay12482 : Numerics.SpanFeatureBounds (atomOwner ⟨12482,by decide⟩) (atomSpan ⟨12482,by decide⟩) (atomLeft ⟨12482,by decide⟩) (atomRight ⟨12482,by decide⟩) := by
  have hs : atomSpan ⟨12482,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12482,by decide⟩ = (⟨148385791,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12482,by decide⟩ = (⟨62601983,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12482_0_0j0
  · exact n12482_0_0j1
  · exact n12482_0_0j2
  · exact n12482_0_0j3
  · exact n12482_0_0j4
  · exact n12482_0_0j5
  · exact n12482_0_0j6
  · exact n12482_0_0j7
  · exact n12482_0_0j8
  · exact n12482_0_0j9
  · exact n12482_0_0j10
private theorem n12483_0_0j0 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12483_0_0v (by simp) n12483_0_0t0
private theorem n12483_0_0j1 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12483_0_0v (by simp) n12483_0_0t1
private theorem n12483_0_0j2 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12483_0_0v (by simp) n12483_0_0t2
private theorem n12483_0_0j3 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12483_0_0v (by simp) n12483_0_0t3
private theorem n12483_0_0j5 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12483_0_0v (by simp) n12483_0_0t5
private theorem n12483_0_0j6 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12483_0_0v (fun _ => activeSpan141) n12483_0_0t6
private theorem n12483_0_0j7 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12483_0_0v (by simp) n12483_0_0t7
private theorem n12483_0_0j8 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12483_0_0v (by simp) n12483_0_0t8
private theorem n12483_0_0j9 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12483_0_0v (by simp) n12483_0_0t9
private theorem n12483_0_0j4 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12483_valid endpointValue12484_valid endpointPass12483_4
private theorem n12483_0_0j10 : SpanFeatureComponent (atomOwner ⟨12483,by decide⟩) 141 (⟨62601983,88473600,by decide,by decide⟩ : ℚ) (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12483_valid endpointValue12484_valid endpointPass12483_10
theorem atomReplay12483 : Numerics.SpanFeatureBounds (atomOwner ⟨12483,by decide⟩) (atomSpan ⟨12483,by decide⟩) (atomLeft ⟨12483,by decide⟩) (atomRight ⟨12483,by decide⟩) := by
  have hs : atomSpan ⟨12483,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12483,by decide⟩ = (⟨62601983,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12483,by decide⟩ = (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12483_0_0j0
  · exact n12483_0_0j1
  · exact n12483_0_0j2
  · exact n12483_0_0j3
  · exact n12483_0_0j4
  · exact n12483_0_0j5
  · exact n12483_0_0j6
  · exact n12483_0_0j7
  · exact n12483_0_0j8
  · exact n12483_0_0j9
  · exact n12483_0_0j10
private theorem n12484_0_0j0 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12484_0_0v (by simp) n12484_0_0t0
private theorem n12484_0_0j1 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12484_0_0v (by simp) n12484_0_0t1
private theorem n12484_0_0j2 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12484_0_0v (by simp) n12484_0_0t2
private theorem n12484_0_0j3 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12484_0_0v (by simp) n12484_0_0t3
private theorem n12484_0_0j5 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12484_0_0v (by simp) n12484_0_0t5
private theorem n12484_0_0j6 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12484_0_0v (fun _ => activeSpan141) n12484_0_0t6
private theorem n12484_0_0j7 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12484_0_0v (by simp) n12484_0_0t7
private theorem n12484_0_0j8 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12484_0_0v (by simp) n12484_0_0t8
private theorem n12484_0_0j9 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12484_0_0v (by simp) n12484_0_0t9
private theorem n12484_0_0j4 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12484_valid endpointValue12485_valid endpointPass12484_4
private theorem n12484_0_0j10 : SpanFeatureComponent (atomOwner ⟨12484,by decide⟩) 141 (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) (⟨18549759,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12484_valid endpointValue12485_valid endpointPass12484_10
theorem atomReplay12484 : Numerics.SpanFeatureBounds (atomOwner ⟨12484,by decide⟩) (atomSpan ⟨12484,by decide⟩) (atomLeft ⟨12484,by decide⟩) (atomRight ⟨12484,by decide⟩) := by
  have hs : atomSpan ⟨12484,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12484,by decide⟩ = (⟨4006637443,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12484,by decide⟩ = (⟨18549759,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12484_0_0j0
  · exact n12484_0_0j1
  · exact n12484_0_0j2
  · exact n12484_0_0j3
  · exact n12484_0_0j4
  · exact n12484_0_0j5
  · exact n12484_0_0j6
  · exact n12484_0_0j7
  · exact n12484_0_0j8
  · exact n12484_0_0j9
  · exact n12484_0_0j10
private theorem n12485_0_0j0 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12485_0_0v (by simp) n12485_0_0t0
private theorem n12485_0_0j1 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12485_0_0v (by simp) n12485_0_0t1
private theorem n12485_0_0j2 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12485_0_0v (by simp) n12485_0_0t2
private theorem n12485_0_0j3 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12485_0_0v (by simp) n12485_0_0t3
private theorem n12485_0_0j5 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12485_0_0v (by simp) n12485_0_0t5
private theorem n12485_0_0j6 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12485_0_0v (fun _ => activeSpan141) n12485_0_0t6
private theorem n12485_0_0j7 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12485_0_0v (by simp) n12485_0_0t7
private theorem n12485_0_0j8 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12485_0_0v (by simp) n12485_0_0t8
private theorem n12485_0_0j9 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12485_0_0v (by simp) n12485_0_0t9
private theorem n12485_0_0j4 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12485_valid endpointValue12486_valid endpointPass12485_4
private theorem n12485_0_0j10 : SpanFeatureComponent (atomOwner ⟨12485,by decide⟩) 141 (⟨18549759,26214400,by decide,by decide⟩ : ℚ) (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12485_valid endpointValue12486_valid endpointPass12485_10
theorem atomReplay12485 : Numerics.SpanFeatureBounds (atomOwner ⟨12485,by decide⟩) (atomSpan ⟨12485,by decide⟩) (atomLeft ⟨12485,by decide⟩) (atomRight ⟨12485,by decide⟩) := by
  have hs : atomSpan ⟨12485,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12485,by decide⟩ = (⟨18549759,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12485,by decide⟩ = (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12485_0_0j0
  · exact n12485_0_0j1
  · exact n12485_0_0j2
  · exact n12485_0_0j3
  · exact n12485_0_0j4
  · exact n12485_0_0j5
  · exact n12485_0_0j6
  · exact n12485_0_0j7
  · exact n12485_0_0j8
  · exact n12485_0_0j9
  · exact n12485_0_0j10
private theorem n12486_0_0j0 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12486_0_0v (by simp) n12486_0_0t0
private theorem n12486_0_0j1 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12486_0_0v (by simp) n12486_0_0t1
private theorem n12486_0_0j2 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12486_0_0v (by simp) n12486_0_0t2
private theorem n12486_0_0j3 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12486_0_0v (by simp) n12486_0_0t3
private theorem n12486_0_0j5 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12486_0_0v (by simp) n12486_0_0t5
private theorem n12486_0_0j6 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12486_0_0v (fun _ => activeSpan141) n12486_0_0t6
private theorem n12486_0_0j7 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12486_0_0v (by simp) n12486_0_0t7
private theorem n12486_0_0j8 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12486_0_0v (by simp) n12486_0_0t8
private theorem n12486_0_0j9 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12486_0_0v (by simp) n12486_0_0t9
private theorem n12486_0_0j4 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12486_valid endpointValue12487_valid endpointPass12486_4
private theorem n12486_0_0j10 : SpanFeatureComponent (atomOwner ⟨12486,by decide⟩) 141 (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) (⟨7826111,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12486_valid endpointValue12487_valid endpointPass12486_10
theorem atomReplay12486 : Numerics.SpanFeatureBounds (atomOwner ⟨12486,by decide⟩) (atomSpan ⟨12486,by decide⟩) (atomLeft ⟨12486,by decide⟩) (atomRight ⟨12486,by decide⟩) := by
  have hs : atomSpan ⟨12486,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12486,by decide⟩ = (⟨4006858409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12486,by decide⟩ = (⟨7826111,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12486_0_0j0
  · exact n12486_0_0j1
  · exact n12486_0_0j2
  · exact n12486_0_0j3
  · exact n12486_0_0j4
  · exact n12486_0_0j5
  · exact n12486_0_0j6
  · exact n12486_0_0j7
  · exact n12486_0_0j8
  · exact n12486_0_0j9
  · exact n12486_0_0j10
private theorem n12487_0_0j0 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12487_0_0v (by simp) n12487_0_0t0
private theorem n12487_0_0j1 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12487_0_0v (by simp) n12487_0_0t1
private theorem n12487_0_0j2 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12487_0_0v (by simp) n12487_0_0t2
private theorem n12487_0_0j3 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12487_0_0v (by simp) n12487_0_0t3
private theorem n12487_0_0j5 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12487_0_0v (by simp) n12487_0_0t5
private theorem n12487_0_0j6 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12487_0_0v (fun _ => activeSpan141) n12487_0_0t6
private theorem n12487_0_0j7 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12487_0_0v (by simp) n12487_0_0t7
private theorem n12487_0_0j8 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12487_0_0v (by simp) n12487_0_0t8
private theorem n12487_0_0j9 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12487_0_0v (by simp) n12487_0_0t9
private theorem n12487_0_0j4 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12487_valid endpointValue12488_valid endpointPass12487_4
private theorem n12487_0_0j10 : SpanFeatureComponent (atomOwner ⟨12487,by decide⟩) 141 (⟨7826111,11059200,by decide,by decide⟩ : ℚ) (⟨148410341,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12487_valid endpointValue12488_valid endpointPass12487_10
theorem atomReplay12487 : Numerics.SpanFeatureBounds (atomOwner ⟨12487,by decide⟩) (atomSpan ⟨12487,by decide⟩) (atomLeft ⟨12487,by decide⟩) (atomRight ⟨12487,by decide⟩) := by
  have hs : atomSpan ⟨12487,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12487,by decide⟩ = (⟨7826111,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12487,by decide⟩ = (⟨148410341,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12487_0_0j0
  · exact n12487_0_0j1
  · exact n12487_0_0j2
  · exact n12487_0_0j3
  · exact n12487_0_0j4
  · exact n12487_0_0j5
  · exact n12487_0_0j6
  · exact n12487_0_0j7
  · exact n12487_0_0j8
  · exact n12487_0_0j9
  · exact n12487_0_0j10
private theorem n12488_0_0j0 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12488_0_0v (by simp) n12488_0_0t0
private theorem n12488_0_0j1 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12488_0_0v (by simp) n12488_0_0t1
private theorem n12488_0_0j2 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12488_0_0v (by simp) n12488_0_0t2
private theorem n12488_0_0j3 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12488_0_0v (by simp) n12488_0_0t3
private theorem n12488_0_0j5 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12488_0_0v (by simp) n12488_0_0t5
private theorem n12488_0_0j6 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12488_0_0v (fun _ => activeSpan141) n12488_0_0t6
private theorem n12488_0_0j7 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12488_0_0v (by simp) n12488_0_0t7
private theorem n12488_0_0j8 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12488_0_0v (by simp) n12488_0_0t8
private theorem n12488_0_0j9 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12488_0_0v (by simp) n12488_0_0t9
private theorem n12488_0_0j4 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12488_valid endpointValue12489_valid endpointPass12488_4
private theorem n12488_0_0j10 : SpanFeatureComponent (atomOwner ⟨12488,by decide⟩) 141 (⟨148410341,209715200,by decide,by decide⟩ : ℚ) (⟨500898691,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12488_valid endpointValue12489_valid endpointPass12488_10
theorem atomReplay12488 : Numerics.SpanFeatureBounds (atomOwner ⟨12488,by decide⟩) (atomSpan ⟨12488,by decide⟩) (atomLeft ⟨12488,by decide⟩) (atomRight ⟨12488,by decide⟩) := by
  have hs : atomSpan ⟨12488,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12488,by decide⟩ = (⟨148410341,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12488,by decide⟩ = (⟨500898691,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12488_0_0j0
  · exact n12488_0_0j1
  · exact n12488_0_0j2
  · exact n12488_0_0j3
  · exact n12488_0_0j4
  · exact n12488_0_0j5
  · exact n12488_0_0j6
  · exact n12488_0_0j7
  · exact n12488_0_0j8
  · exact n12488_0_0j9
  · exact n12488_0_0j10
private theorem n12489_0_0j0 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12489_0_0v (by simp) n12489_0_0t0
private theorem n12489_0_0j1 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12489_0_0v (by simp) n12489_0_0t1
private theorem n12489_0_0j2 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12489_0_0v (by simp) n12489_0_0t2
private theorem n12489_0_0j3 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12489_0_0v (by simp) n12489_0_0t3
private theorem n12489_0_0j5 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12489_0_0v (by simp) n12489_0_0t5
private theorem n12489_0_0j6 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12489_0_0v (fun _ => activeSpan141) n12489_0_0t6
private theorem n12489_0_0j7 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12489_0_0v (by simp) n12489_0_0t7
private theorem n12489_0_0j8 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12489_0_0v (by simp) n12489_0_0t8
private theorem n12489_0_0j9 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12489_0_0v (by simp) n12489_0_0t9
private theorem n12489_0_0j4 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12489_valid endpointValue12490_valid endpointPass12489_4
private theorem n12489_0_0j10 : SpanFeatureComponent (atomOwner ⟨12489,by decide⟩) 141 (⟨500898691,707788800,by decide,by decide⟩ : ℚ) (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12489_valid endpointValue12490_valid endpointPass12489_10
theorem atomReplay12489 : Numerics.SpanFeatureBounds (atomOwner ⟨12489,by decide⟩) (atomSpan ⟨12489,by decide⟩) (atomLeft ⟨12489,by decide⟩) (atomRight ⟨12489,by decide⟩) := by
  have hs : atomSpan ⟨12489,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12489,by decide⟩ = (⟨500898691,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12489,by decide⟩ = (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12489_0_0j0
  · exact n12489_0_0j1
  · exact n12489_0_0j2
  · exact n12489_0_0j3
  · exact n12489_0_0j4
  · exact n12489_0_0j5
  · exact n12489_0_0j6
  · exact n12489_0_0j7
  · exact n12489_0_0j8
  · exact n12489_0_0j9
  · exact n12489_0_0j10
private theorem n12490_0_0j0 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12490_0_0v (by simp) n12490_0_0t0
private theorem n12490_0_0j1 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12490_0_0v (by simp) n12490_0_0t1
private theorem n12490_0_0j2 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12490_0_0v (by simp) n12490_0_0t2
private theorem n12490_0_0j3 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12490_0_0v (by simp) n12490_0_0t3
private theorem n12490_0_0j5 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12490_0_0v (by simp) n12490_0_0t5
private theorem n12490_0_0j6 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12490_0_0v (fun _ => activeSpan141) n12490_0_0t6
private theorem n12490_0_0j7 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12490_0_0v (by simp) n12490_0_0t7
private theorem n12490_0_0j8 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12490_0_0v (by simp) n12490_0_0t8
private theorem n12490_0_0j9 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12490_0_0v (by simp) n12490_0_0t9
private theorem n12490_0_0j4 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12490_valid endpointValue12491_valid endpointPass12490_4
private theorem n12490_0_0j10 : SpanFeatureComponent (atomOwner ⟨12490,by decide⟩) 141 (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) (⟨2319103,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12490_valid endpointValue12491_valid endpointPass12490_10
theorem atomReplay12490 : Numerics.SpanFeatureBounds (atomOwner ⟨12490,by decide⟩) (atomSpan ⟨12490,by decide⟩) (atomLeft ⟨12490,by decide⟩) (atomRight ⟨12490,by decide⟩) := by
  have hs : atomSpan ⟨12490,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12490,by decide⟩ = (⟨4007299789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12490,by decide⟩ = (⟨2319103,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12490_0_0j0
  · exact n12490_0_0j1
  · exact n12490_0_0j2
  · exact n12490_0_0j3
  · exact n12490_0_0j4
  · exact n12490_0_0j5
  · exact n12490_0_0j6
  · exact n12490_0_0j7
  · exact n12490_0_0j8
  · exact n12490_0_0j9
  · exact n12490_0_0j10
private theorem n12491_0_0j0 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12491_0_0v (by simp) n12491_0_0t0
private theorem n12491_0_0j1 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12491_0_0v (by simp) n12491_0_0t1
private theorem n12491_0_0j2 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12491_0_0v (by simp) n12491_0_0t2
private theorem n12491_0_0j3 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12491_0_0v (by simp) n12491_0_0t3
private theorem n12491_0_0j5 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12491_0_0v (by simp) n12491_0_0t5
private theorem n12491_0_0j6 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12491_0_0v (fun _ => activeSpan141) n12491_0_0t6
private theorem n12491_0_0j7 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12491_0_0v (by simp) n12491_0_0t7
private theorem n12491_0_0j8 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12491_0_0v (by simp) n12491_0_0t8
private theorem n12491_0_0j9 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12491_0_0v (by simp) n12491_0_0t9
private theorem n12491_0_0j4 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12491_valid endpointValue12492_valid endpointPass12491_4
private theorem n12491_0_0j10 : SpanFeatureComponent (atomOwner ⟨12491,by decide⟩) 141 (⟨2319103,3276800,by decide,by decide⟩ : ℚ) (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12491_valid endpointValue12492_valid endpointPass12491_10
theorem atomReplay12491 : Numerics.SpanFeatureBounds (atomOwner ⟨12491,by decide⟩) (atomSpan ⟨12491,by decide⟩) (atomLeft ⟨12491,by decide⟩) (atomRight ⟨12491,by decide⟩) := by
  have hs : atomSpan ⟨12491,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12491,by decide⟩ = (⟨2319103,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12491,by decide⟩ = (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12491_0_0j0
  · exact n12491_0_0j1
  · exact n12491_0_0j2
  · exact n12491_0_0j3
  · exact n12491_0_0j4
  · exact n12491_0_0j5
  · exact n12491_0_0j6
  · exact n12491_0_0j7
  · exact n12491_0_0j8
  · exact n12491_0_0j9
  · exact n12491_0_0j10
private theorem n12492_0_0j0 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12492_0_0v (by simp) n12492_0_0t0
private theorem n12492_0_0j1 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12492_0_0v (by simp) n12492_0_0t1
private theorem n12492_0_0j2 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12492_0_0v (by simp) n12492_0_0t2
private theorem n12492_0_0j3 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12492_0_0v (by simp) n12492_0_0t3
private theorem n12492_0_0j5 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12492_0_0v (by simp) n12492_0_0t5
private theorem n12492_0_0j6 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12492_0_0v (fun _ => activeSpan141) n12492_0_0t6
private theorem n12492_0_0j7 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12492_0_0v (by simp) n12492_0_0t7
private theorem n12492_0_0j8 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12492_0_0v (by simp) n12492_0_0t8
private theorem n12492_0_0j9 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12492_0_0v (by simp) n12492_0_0t9
private theorem n12492_0_0j4 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12492_valid endpointValue12493_valid endpointPass12492_4
private theorem n12492_0_0j10 : SpanFeatureComponent (atomOwner ⟨12492,by decide⟩) 141 (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) (⟨500953769,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12492_valid endpointValue12493_valid endpointPass12492_10
theorem atomReplay12492 : Numerics.SpanFeatureBounds (atomOwner ⟨12492,by decide⟩) (atomSpan ⟨12492,by decide⟩) (atomLeft ⟨12492,by decide⟩) (atomRight ⟨12492,by decide⟩) := by
  have hs : atomSpan ⟨12492,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12492,by decide⟩ = (⟨4007520107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12492,by decide⟩ = (⟨500953769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12492_0_0j0
  · exact n12492_0_0j1
  · exact n12492_0_0j2
  · exact n12492_0_0j3
  · exact n12492_0_0j4
  · exact n12492_0_0j5
  · exact n12492_0_0j6
  · exact n12492_0_0j7
  · exact n12492_0_0j8
  · exact n12492_0_0j9
  · exact n12492_0_0j10
private theorem n12493_0_0j0 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12493_0_0v (by simp) n12493_0_0t0
private theorem n12493_0_0j1 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12493_0_0v (by simp) n12493_0_0t1
private theorem n12493_0_0j2 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12493_0_0v (by simp) n12493_0_0t2
private theorem n12493_0_0j3 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12493_0_0v (by simp) n12493_0_0t3
private theorem n12493_0_0j5 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12493_0_0v (by simp) n12493_0_0t5
private theorem n12493_0_0j6 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12493_0_0v (fun _ => activeSpan141) n12493_0_0t6
private theorem n12493_0_0j7 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12493_0_0v (by simp) n12493_0_0t7
private theorem n12493_0_0j8 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12493_0_0v (by simp) n12493_0_0t8
private theorem n12493_0_0j9 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12493_0_0v (by simp) n12493_0_0t9
private theorem n12493_0_0j4 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12493_valid endpointValue12494_valid endpointPass12493_4
private theorem n12493_0_0j10 : SpanFeatureComponent (atomOwner ⟨12493,by decide⟩) 141 (⟨500953769,707788800,by decide,by decide⟩ : ℚ) (⟨148434819,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12493_valid endpointValue12494_valid endpointPass12493_10
theorem atomReplay12493 : Numerics.SpanFeatureBounds (atomOwner ⟨12493,by decide⟩) (atomSpan ⟨12493,by decide⟩) (atomLeft ⟨12493,by decide⟩) (atomRight ⟨12493,by decide⟩) := by
  have hs : atomSpan ⟨12493,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12493,by decide⟩ = (⟨500953769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12493,by decide⟩ = (⟨148434819,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12493_0_0j0
  · exact n12493_0_0j1
  · exact n12493_0_0j2
  · exact n12493_0_0j3
  · exact n12493_0_0j4
  · exact n12493_0_0j5
  · exact n12493_0_0j6
  · exact n12493_0_0j7
  · exact n12493_0_0j8
  · exact n12493_0_0j9
  · exact n12493_0_0j10
private theorem n12494_0_0j0 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12494_0_0v (by simp) n12494_0_0t0
private theorem n12494_0_0j1 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12494_0_0v (by simp) n12494_0_0t1
private theorem n12494_0_0j2 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12494_0_0v (by simp) n12494_0_0t2
private theorem n12494_0_0j3 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12494_0_0v (by simp) n12494_0_0t3
private theorem n12494_0_0j5 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12494_0_0v (by simp) n12494_0_0t5
private theorem n12494_0_0j6 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12494_0_0v (fun _ => activeSpan141) n12494_0_0t6
private theorem n12494_0_0j7 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12494_0_0v (by simp) n12494_0_0t7
private theorem n12494_0_0j8 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12494_0_0v (by simp) n12494_0_0t8
private theorem n12494_0_0j9 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12494_0_0v (by simp) n12494_0_0t9
private theorem n12494_0_0j4 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12494_valid endpointValue12495_valid endpointPass12494_4
private theorem n12494_0_0j10 : SpanFeatureComponent (atomOwner ⟨12494,by decide⟩) 141 (⟨148434819,209715200,by decide,by decide⟩ : ℚ) (⟨978479,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12494_valid endpointValue12495_valid endpointPass12494_10
theorem atomReplay12494 : Numerics.SpanFeatureBounds (atomOwner ⟨12494,by decide⟩) (atomSpan ⟨12494,by decide⟩) (atomLeft ⟨12494,by decide⟩) (atomRight ⟨12494,by decide⟩) := by
  have hs : atomSpan ⟨12494,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12494,by decide⟩ = (⟨148434819,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12494,by decide⟩ = (⟨978479,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12494_0_0j0
  · exact n12494_0_0j1
  · exact n12494_0_0j2
  · exact n12494_0_0j3
  · exact n12494_0_0j4
  · exact n12494_0_0j5
  · exact n12494_0_0j6
  · exact n12494_0_0j7
  · exact n12494_0_0j8
  · exact n12494_0_0j9
  · exact n12494_0_0j10
private theorem n12495_0_0j0 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12495_0_0v (by simp) n12495_0_0t0
private theorem n12495_0_0j1 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12495_0_0v (by simp) n12495_0_0t1
private theorem n12495_0_0j2 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12495_0_0v (by simp) n12495_0_0t2
private theorem n12495_0_0j3 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12495_0_0v (by simp) n12495_0_0t3
private theorem n12495_0_0j5 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12495_0_0v (by simp) n12495_0_0t5
private theorem n12495_0_0j6 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12495_0_0v (fun _ => activeSpan141) n12495_0_0t6
private theorem n12495_0_0j7 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12495_0_0v (by simp) n12495_0_0t7
private theorem n12495_0_0j8 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12495_0_0v (by simp) n12495_0_0t8
private theorem n12495_0_0j9 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12495_0_0v (by simp) n12495_0_0t9
private theorem n12495_0_0j4 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12495_valid endpointValue12496_valid endpointPass12495_4
private theorem n12495_0_0j10 : SpanFeatureComponent (atomOwner ⟨12495,by decide⟩) 141 (⟨978479,1382400,by decide,by decide⟩ : ℚ) (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12495_valid endpointValue12496_valid endpointPass12495_10
theorem atomReplay12495 : Numerics.SpanFeatureBounds (atomOwner ⟨12495,by decide⟩) (atomSpan ⟨12495,by decide⟩) (atomLeft ⟨12495,by decide⟩) (atomRight ⟨12495,by decide⟩) := by
  have hs : atomSpan ⟨12495,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12495,by decide⟩ = (⟨978479,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12495,by decide⟩ = (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12495_0_0j0
  · exact n12495_0_0j1
  · exact n12495_0_0j2
  · exact n12495_0_0j3
  · exact n12495_0_0j4
  · exact n12495_0_0j5
  · exact n12495_0_0j6
  · exact n12495_0_0j7
  · exact n12495_0_0j8
  · exact n12495_0_0j9
  · exact n12495_0_0j10
private theorem n12496_0_0j0 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12496_0_0v (by simp) n12496_0_0t0
private theorem n12496_0_0j1 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12496_0_0v (by simp) n12496_0_0t1
private theorem n12496_0_0j2 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12496_0_0v (by simp) n12496_0_0t2
private theorem n12496_0_0j3 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12496_0_0v (by simp) n12496_0_0t3
private theorem n12496_0_0j5 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12496_0_0v (by simp) n12496_0_0t5
private theorem n12496_0_0j6 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12496_0_0v (fun _ => activeSpan141) n12496_0_0t6
private theorem n12496_0_0j7 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12496_0_0v (by simp) n12496_0_0t7
private theorem n12496_0_0j8 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12496_0_0v (by simp) n12496_0_0t8
private theorem n12496_0_0j9 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12496_0_0v (by simp) n12496_0_0t9
private theorem n12496_0_0j4 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12496_valid endpointValue12497_valid endpointPass12496_4
private theorem n12496_0_0j10 : SpanFeatureComponent (atomOwner ⟨12496,by decide⟩) 141 (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) (⟨18555877,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12496_valid endpointValue12497_valid endpointPass12496_10
theorem atomReplay12496 : Numerics.SpanFeatureBounds (atomOwner ⟨12496,by decide⟩) (atomSpan ⟨12496,by decide⟩) (atomLeft ⟨12496,by decide⟩) (atomRight ⟨12496,by decide⟩) := by
  have hs : atomSpan ⟨12496,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12496,by decide⟩ = (⟨4007959759,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12496,by decide⟩ = (⟨18555877,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12496_0_0j0
  · exact n12496_0_0j1
  · exact n12496_0_0j2
  · exact n12496_0_0j3
  · exact n12496_0_0j4
  · exact n12496_0_0j5
  · exact n12496_0_0j6
  · exact n12496_0_0j7
  · exact n12496_0_0j8
  · exact n12496_0_0j9
  · exact n12496_0_0j10
private theorem n12497_0_0j0 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12497_0_0v (by simp) n12497_0_0t0
private theorem n12497_0_0j1 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12497_0_0v (by simp) n12497_0_0t1
private theorem n12497_0_0j2 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12497_0_0v (by simp) n12497_0_0t2
private theorem n12497_0_0j3 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12497_0_0v (by simp) n12497_0_0t3
private theorem n12497_0_0j5 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12497_0_0v (by simp) n12497_0_0t5
private theorem n12497_0_0j6 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12497_0_0v (fun _ => activeSpan141) n12497_0_0t6
private theorem n12497_0_0j7 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12497_0_0v (by simp) n12497_0_0t7
private theorem n12497_0_0j8 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12497_0_0v (by simp) n12497_0_0t8
private theorem n12497_0_0j9 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12497_0_0v (by simp) n12497_0_0t9
private theorem n12497_0_0j4 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12497_valid endpointValue12498_valid endpointPass12497_4
private theorem n12497_0_0j10 : SpanFeatureComponent (atomOwner ⟨12497,by decide⟩) 141 (⟨18555877,26214400,by decide,by decide⟩ : ℚ) (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12497_valid endpointValue12498_valid endpointPass12497_10
theorem atomReplay12497 : Numerics.SpanFeatureBounds (atomOwner ⟨12497,by decide⟩) (atomSpan ⟨12497,by decide⟩) (atomLeft ⟨12497,by decide⟩) (atomRight ⟨12497,by decide⟩) := by
  have hs : atomSpan ⟨12497,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12497,by decide⟩ = (⟨18555877,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12497,by decide⟩ = (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12497_0_0j0
  · exact n12497_0_0j1
  · exact n12497_0_0j2
  · exact n12497_0_0j3
  · exact n12497_0_0j4
  · exact n12497_0_0j5
  · exact n12497_0_0j6
  · exact n12497_0_0j7
  · exact n12497_0_0j8
  · exact n12497_0_0j9
  · exact n12497_0_0j10
private theorem n12498_0_0j0 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12498_0_0v (by simp) n12498_0_0t0
private theorem n12498_0_0j1 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12498_0_0v (by simp) n12498_0_0t1
private theorem n12498_0_0j2 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12498_0_0v (by simp) n12498_0_0t2
private theorem n12498_0_0j3 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12498_0_0v (by simp) n12498_0_0t3
private theorem n12498_0_0j5 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12498_0_0v (by simp) n12498_0_0t5
private theorem n12498_0_0j6 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12498_0_0v (fun _ => activeSpan141) n12498_0_0t6
private theorem n12498_0_0j7 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12498_0_0v (by simp) n12498_0_0t7
private theorem n12498_0_0j8 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12498_0_0v (by simp) n12498_0_0t8
private theorem n12498_0_0j9 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12498_0_0v (by simp) n12498_0_0t9
private theorem n12498_0_0j4 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12498_valid endpointValue12499_valid endpointPass12498_4
private theorem n12498_0_0j10 : SpanFeatureComponent (atomOwner ⟨12498,by decide⟩) 141 (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) (⟨62629507,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12498_valid endpointValue12499_valid endpointPass12498_10
theorem atomReplay12498 : Numerics.SpanFeatureBounds (atomOwner ⟨12498,by decide⟩) (atomSpan ⟨12498,by decide⟩) (atomLeft ⟨12498,by decide⟩) (atomRight ⟨12498,by decide⟩) := by
  have hs : atomSpan ⟨12498,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12498,by decide⟩ = (⟨4008178997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12498,by decide⟩ = (⟨62629507,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12498_0_0j0
  · exact n12498_0_0j1
  · exact n12498_0_0j2
  · exact n12498_0_0j3
  · exact n12498_0_0j4
  · exact n12498_0_0j5
  · exact n12498_0_0j6
  · exact n12498_0_0j7
  · exact n12498_0_0j8
  · exact n12498_0_0j9
  · exact n12498_0_0j10
private theorem n12499_0_0j0 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12499_0_0v (by simp) n12499_0_0t0
private theorem n12499_0_0j1 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12499_0_0v (by simp) n12499_0_0t1
private theorem n12499_0_0j2 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12499_0_0v (by simp) n12499_0_0t2
private theorem n12499_0_0j3 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12499_0_0v (by simp) n12499_0_0t3
private theorem n12499_0_0j5 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12499_0_0v (by simp) n12499_0_0t5
private theorem n12499_0_0j6 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12499_0_0v (fun _ => activeSpan141) n12499_0_0t6
private theorem n12499_0_0j7 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12499_0_0v (by simp) n12499_0_0t7
private theorem n12499_0_0j8 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12499_0_0v (by simp) n12499_0_0t8
private theorem n12499_0_0j9 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12499_0_0v (by simp) n12499_0_0t9
private theorem n12499_0_0j4 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12499_valid endpointValue12500_valid endpointPass12499_4
private theorem n12499_0_0j10 : SpanFeatureComponent (atomOwner ⟨12499,by decide⟩) 141 (⟨62629507,88473600,by decide,by decide⟩ : ℚ) (⟨148459177,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12499_valid endpointValue12500_valid endpointPass12499_10
theorem atomReplay12499 : Numerics.SpanFeatureBounds (atomOwner ⟨12499,by decide⟩) (atomSpan ⟨12499,by decide⟩) (atomLeft ⟨12499,by decide⟩) (atomRight ⟨12499,by decide⟩) := by
  have hs : atomSpan ⟨12499,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12499,by decide⟩ = (⟨62629507,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12499,by decide⟩ = (⟨148459177,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12499_0_0j0
  · exact n12499_0_0j1
  · exact n12499_0_0j2
  · exact n12499_0_0j3
  · exact n12499_0_0j4
  · exact n12499_0_0j5
  · exact n12499_0_0j6
  · exact n12499_0_0j7
  · exact n12499_0_0j8
  · exact n12499_0_0j9
  · exact n12499_0_0j10
private theorem n12500_0_0j0 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12500_0_0v (by simp) n12500_0_0t0
private theorem n12500_0_0j1 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12500_0_0v (by simp) n12500_0_0t1
private theorem n12500_0_0j2 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12500_0_0v (by simp) n12500_0_0t2
private theorem n12500_0_0j3 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12500_0_0v (by simp) n12500_0_0t3
private theorem n12500_0_0j5 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12500_0_0v (by simp) n12500_0_0t5
private theorem n12500_0_0j6 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12500_0_0v (fun _ => activeSpan141) n12500_0_0t6
private theorem n12500_0_0j7 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12500_0_0v (by simp) n12500_0_0t7
private theorem n12500_0_0j8 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12500_0_0v (by simp) n12500_0_0t8
private theorem n12500_0_0j9 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12500_0_0v (by simp) n12500_0_0t9
private theorem n12500_0_0j4 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12500_valid endpointValue12501_valid endpointPass12500_4
private theorem n12500_0_0j10 : SpanFeatureComponent (atomOwner ⟨12500,by decide⟩) 141 (⟨148459177,209715200,by decide,by decide⟩ : ℚ) (⟨501063373,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12500_valid endpointValue12501_valid endpointPass12500_10
theorem atomReplay12500 : Numerics.SpanFeatureBounds (atomOwner ⟨12500,by decide⟩) (atomSpan ⟨12500,by decide⟩) (atomLeft ⟨12500,by decide⟩) (atomRight ⟨12500,by decide⟩) := by
  have hs : atomSpan ⟨12500,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12500,by decide⟩ = (⟨148459177,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12500,by decide⟩ = (⟨501063373,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12500_0_0j0
  · exact n12500_0_0j1
  · exact n12500_0_0j2
  · exact n12500_0_0j3
  · exact n12500_0_0j4
  · exact n12500_0_0j5
  · exact n12500_0_0j6
  · exact n12500_0_0j7
  · exact n12500_0_0j8
  · exact n12500_0_0j9
  · exact n12500_0_0j10
private theorem n12501_0_0j0 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12501_0_0v (by simp) n12501_0_0t0
private theorem n12501_0_0j1 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12501_0_0v (by simp) n12501_0_0t1
private theorem n12501_0_0j2 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12501_0_0v (by simp) n12501_0_0t2
private theorem n12501_0_0j3 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12501_0_0v (by simp) n12501_0_0t3
private theorem n12501_0_0j5 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12501_0_0v (by simp) n12501_0_0t5
private theorem n12501_0_0j6 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12501_0_0v (fun _ => activeSpan141) n12501_0_0t6
private theorem n12501_0_0j7 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12501_0_0v (by simp) n12501_0_0t7
private theorem n12501_0_0j8 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12501_0_0v (by simp) n12501_0_0t8
private theorem n12501_0_0j9 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12501_0_0v (by simp) n12501_0_0t9
private theorem n12501_0_0j4 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12501_valid endpointValue12502_valid endpointPass12501_4
private theorem n12501_0_0j10 : SpanFeatureComponent (atomOwner ⟨12501,by decide⟩) 141 (⟨501063373,707788800,by decide,by decide⟩ : ℚ) (⟨289983,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12501_valid endpointValue12502_valid endpointPass12501_10
theorem atomReplay12501 : Numerics.SpanFeatureBounds (atomOwner ⟨12501,by decide⟩) (atomSpan ⟨12501,by decide⟩) (atomLeft ⟨12501,by decide⟩) (atomRight ⟨12501,by decide⟩) := by
  have hs : atomSpan ⟨12501,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12501,by decide⟩ = (⟨501063373,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12501,by decide⟩ = (⟨289983,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12501_0_0j0
  · exact n12501_0_0j1
  · exact n12501_0_0j2
  · exact n12501_0_0j3
  · exact n12501_0_0j4
  · exact n12501_0_0j5
  · exact n12501_0_0j6
  · exact n12501_0_0j7
  · exact n12501_0_0j8
  · exact n12501_0_0j9
  · exact n12501_0_0j10
private theorem n12502_0_0j0 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12502_0_0v (by simp) n12502_0_0t0
private theorem n12502_0_0j1 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12502_0_0v (by simp) n12502_0_0t1
private theorem n12502_0_0j2 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12502_0_0v (by simp) n12502_0_0t2
private theorem n12502_0_0j3 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12502_0_0v (by simp) n12502_0_0t3
private theorem n12502_0_0j5 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12502_0_0v (by simp) n12502_0_0t5
private theorem n12502_0_0j6 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12502_0_0v (fun _ => activeSpan141) n12502_0_0t6
private theorem n12502_0_0j7 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12502_0_0v (by simp) n12502_0_0t7
private theorem n12502_0_0j8 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12502_0_0v (by simp) n12502_0_0t8
private theorem n12502_0_0j9 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12502_0_0v (by simp) n12502_0_0t9
private theorem n12502_0_0j4 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12502_valid endpointValue12503_valid endpointPass12502_4
private theorem n12502_0_0j10 : SpanFeatureComponent (atomOwner ⟨12502,by decide⟩) 141 (⟨289983,409600,by decide,by decide⟩ : ℚ) (⟨501117803,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12502_valid endpointValue12503_valid endpointPass12502_10
theorem atomReplay12502 : Numerics.SpanFeatureBounds (atomOwner ⟨12502,by decide⟩) (atomSpan ⟨12502,by decide⟩) (atomLeft ⟨12502,by decide⟩) (atomRight ⟨12502,by decide⟩) := by
  have hs : atomSpan ⟨12502,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12502,by decide⟩ = (⟨289983,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12502,by decide⟩ = (⟨501117803,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12502_0_0j0
  · exact n12502_0_0j1
  · exact n12502_0_0j2
  · exact n12502_0_0j3
  · exact n12502_0_0j4
  · exact n12502_0_0j5
  · exact n12502_0_0j6
  · exact n12502_0_0j7
  · exact n12502_0_0j8
  · exact n12502_0_0j9
  · exact n12502_0_0j10
private theorem n12503_0_0j0 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12503_0_0v (by simp) n12503_0_0t0
private theorem n12503_0_0j1 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12503_0_0v (by simp) n12503_0_0t1
private theorem n12503_0_0j2 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12503_0_0v (by simp) n12503_0_0t2
private theorem n12503_0_0j3 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12503_0_0v (by simp) n12503_0_0t3
private theorem n12503_0_0j5 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12503_0_0v (by simp) n12503_0_0t5
private theorem n12503_0_0j6 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12503_0_0v (fun _ => activeSpan141) n12503_0_0t6
private theorem n12503_0_0j7 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12503_0_0v (by simp) n12503_0_0t7
private theorem n12503_0_0j8 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12503_0_0v (by simp) n12503_0_0t8
private theorem n12503_0_0j9 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12503_0_0v (by simp) n12503_0_0t9
private theorem n12503_0_0j4 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12503_valid endpointValue12504_valid endpointPass12503_4
private theorem n12503_0_0j10 : SpanFeatureComponent (atomOwner ⟨12503,by decide⟩) 141 (⟨501117803,707788800,by decide,by decide⟩ : ℚ) (⟨62643113,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12503_valid endpointValue12504_valid endpointPass12503_10
theorem atomReplay12503 : Numerics.SpanFeatureBounds (atomOwner ⟨12503,by decide⟩) (atomSpan ⟨12503,by decide⟩) (atomLeft ⟨12503,by decide⟩) (atomRight ⟨12503,by decide⟩) := by
  have hs : atomSpan ⟨12503,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12503,by decide⟩ = (⟨501117803,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12503,by decide⟩ = (⟨62643113,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12503_0_0j0
  · exact n12503_0_0j1
  · exact n12503_0_0j2
  · exact n12503_0_0j3
  · exact n12503_0_0j4
  · exact n12503_0_0j5
  · exact n12503_0_0j6
  · exact n12503_0_0j7
  · exact n12503_0_0j8
  · exact n12503_0_0j9
  · exact n12503_0_0j10
private theorem n12504_0_0j0 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12504_0_0v (by simp) n12504_0_0t0
private theorem n12504_0_0j1 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12504_0_0v (by simp) n12504_0_0t1
private theorem n12504_0_0j2 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12504_0_0v (by simp) n12504_0_0t2
private theorem n12504_0_0j3 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12504_0_0v (by simp) n12504_0_0t3
private theorem n12504_0_0j5 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12504_0_0v (by simp) n12504_0_0t5
private theorem n12504_0_0j6 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12504_0_0v (fun _ => activeSpan141) n12504_0_0t6
private theorem n12504_0_0j7 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12504_0_0v (by simp) n12504_0_0t7
private theorem n12504_0_0j8 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12504_0_0v (by simp) n12504_0_0t8
private theorem n12504_0_0j9 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12504_0_0v (by simp) n12504_0_0t9
private theorem n12504_0_0j4 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12504_valid endpointValue12505_valid endpointPass12504_4
private theorem n12504_0_0j10 : SpanFeatureComponent (atomOwner ⟨12504,by decide⟩) 141 (⟨62643113,88473600,by decide,by decide⟩ : ℚ) (⟨18561923,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12504_valid endpointValue12505_valid endpointPass12504_10
theorem atomReplay12504 : Numerics.SpanFeatureBounds (atomOwner ⟨12504,by decide⟩) (atomSpan ⟨12504,by decide⟩) (atomLeft ⟨12504,by decide⟩) (atomRight ⟨12504,by decide⟩) := by
  have hs : atomSpan ⟨12504,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12504,by decide⟩ = (⟨62643113,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12504,by decide⟩ = (⟨18561923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12504_0_0j0
  · exact n12504_0_0j1
  · exact n12504_0_0j2
  · exact n12504_0_0j3
  · exact n12504_0_0j4
  · exact n12504_0_0j5
  · exact n12504_0_0j6
  · exact n12504_0_0j7
  · exact n12504_0_0j8
  · exact n12504_0_0j9
  · exact n12504_0_0j10
private theorem n12505_0_0j0 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12505_0_0v (by simp) n12505_0_0t0
private theorem n12505_0_0j1 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12505_0_0v (by simp) n12505_0_0t1
private theorem n12505_0_0j2 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12505_0_0v (by simp) n12505_0_0t2
private theorem n12505_0_0j3 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12505_0_0v (by simp) n12505_0_0t3
private theorem n12505_0_0j5 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12505_0_0v (by simp) n12505_0_0t5
private theorem n12505_0_0j6 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12505_0_0v (fun _ => activeSpan141) n12505_0_0t6
private theorem n12505_0_0j7 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12505_0_0v (by simp) n12505_0_0t7
private theorem n12505_0_0j8 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12505_0_0v (by simp) n12505_0_0t8
private theorem n12505_0_0j9 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12505_0_0v (by simp) n12505_0_0t9
private theorem n12505_0_0j4 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12505_valid endpointValue12506_valid endpointPass12505_4
private theorem n12505_0_0j10 : SpanFeatureComponent (atomOwner ⟨12505,by decide⟩) 141 (⟨18561923,26214400,by decide,by decide⟩ : ℚ) (⟨122363,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12505_valid endpointValue12506_valid endpointPass12505_10
theorem atomReplay12505 : Numerics.SpanFeatureBounds (atomOwner ⟨12505,by decide⟩) (atomSpan ⟨12505,by decide⟩) (atomLeft ⟨12505,by decide⟩) (atomRight ⟨12505,by decide⟩) := by
  have hs : atomSpan ⟨12505,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12505,by decide⟩ = (⟨18561923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12505,by decide⟩ = (⟨122363,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12505_0_0j0
  · exact n12505_0_0j1
  · exact n12505_0_0j2
  · exact n12505_0_0j3
  · exact n12505_0_0j4
  · exact n12505_0_0j5
  · exact n12505_0_0j6
  · exact n12505_0_0j7
  · exact n12505_0_0j8
  · exact n12505_0_0j9
  · exact n12505_0_0j10
private theorem n12506_0_0j0 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12506_0_0v (by simp) n12506_0_0t0
private theorem n12506_0_0j1 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12506_0_0v (by simp) n12506_0_0t1
private theorem n12506_0_0j2 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12506_0_0v (by simp) n12506_0_0t2
private theorem n12506_0_0j3 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12506_0_0v (by simp) n12506_0_0t3
private theorem n12506_0_0j5 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12506_0_0v (by simp) n12506_0_0t5
private theorem n12506_0_0j6 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12506_0_0v (fun _ => activeSpan141) n12506_0_0t6
private theorem n12506_0_0j7 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12506_0_0v (by simp) n12506_0_0t7
private theorem n12506_0_0j8 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12506_0_0v (by simp) n12506_0_0t8
private theorem n12506_0_0j9 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12506_0_0v (by simp) n12506_0_0t9
private theorem n12506_0_0j4 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12506_valid endpointValue12507_valid endpointPass12506_4
private theorem n12506_0_0j10 : SpanFeatureComponent (atomOwner ⟨12506,by decide⟩) 141 (⟨122363,172800,by decide,by decide⟩ : ℚ) (⟨501225679,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12506_valid endpointValue12507_valid endpointPass12506_10
theorem atomReplay12506 : Numerics.SpanFeatureBounds (atomOwner ⟨12506,by decide⟩) (atomSpan ⟨12506,by decide⟩) (atomLeft ⟨12506,by decide⟩) (atomRight ⟨12506,by decide⟩) := by
  have hs : atomSpan ⟨12506,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12506,by decide⟩ = (⟨122363,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12506,by decide⟩ = (⟨501225679,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12506_0_0j0
  · exact n12506_0_0j1
  · exact n12506_0_0j2
  · exact n12506_0_0j3
  · exact n12506_0_0j4
  · exact n12506_0_0j5
  · exact n12506_0_0j6
  · exact n12506_0_0j7
  · exact n12506_0_0j8
  · exact n12506_0_0j9
  · exact n12506_0_0j10
private theorem n12507_0_0j0 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12507_0_0v (by simp) n12507_0_0t0
private theorem n12507_0_0j1 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12507_0_0v (by simp) n12507_0_0t1
private theorem n12507_0_0j2 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12507_0_0v (by simp) n12507_0_0t2
private theorem n12507_0_0j3 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12507_0_0v (by simp) n12507_0_0t3
private theorem n12507_0_0j5 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12507_0_0v (by simp) n12507_0_0t5
private theorem n12507_0_0j6 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12507_0_0v (fun _ => activeSpan141) n12507_0_0t6
private theorem n12507_0_0j7 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12507_0_0v (by simp) n12507_0_0t7
private theorem n12507_0_0j8 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12507_0_0v (by simp) n12507_0_0t8
private theorem n12507_0_0j9 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12507_0_0v (by simp) n12507_0_0t9
private theorem n12507_0_0j4 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12507_valid endpointValue12508_valid endpointPass12507_4
private theorem n12507_0_0j10 : SpanFeatureComponent (atomOwner ⟨12507,by decide⟩) 141 (⟨501225679,707788800,by decide,by decide⟩ : ℚ) (⟨2320613,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12507_valid endpointValue12508_valid endpointPass12507_10
theorem atomReplay12507 : Numerics.SpanFeatureBounds (atomOwner ⟨12507,by decide⟩) (atomSpan ⟨12507,by decide⟩) (atomLeft ⟨12507,by decide⟩) (atomRight ⟨12507,by decide⟩) := by
  have hs : atomSpan ⟨12507,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12507,by decide⟩ = (⟨501225679,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12507,by decide⟩ = (⟨2320613,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12507_0_0j0
  · exact n12507_0_0j1
  · exact n12507_0_0j2
  · exact n12507_0_0j3
  · exact n12507_0_0j4
  · exact n12507_0_0j5
  · exact n12507_0_0j6
  · exact n12507_0_0j7
  · exact n12507_0_0j8
  · exact n12507_0_0j9
  · exact n12507_0_0j10
private theorem n12508_0_0j0 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12508_0_0v (by simp) n12508_0_0t0
private theorem n12508_0_0j1 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12508_0_0v (by simp) n12508_0_0t1
private theorem n12508_0_0j2 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12508_0_0v (by simp) n12508_0_0t2
private theorem n12508_0_0j3 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12508_0_0v (by simp) n12508_0_0t3
private theorem n12508_0_0j5 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12508_0_0v (by simp) n12508_0_0t5
private theorem n12508_0_0j6 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12508_0_0v (fun _ => activeSpan141) n12508_0_0t6
private theorem n12508_0_0j7 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12508_0_0v (by simp) n12508_0_0t7
private theorem n12508_0_0j8 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12508_0_0v (by simp) n12508_0_0t8
private theorem n12508_0_0j9 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12508_0_0v (by simp) n12508_0_0t9
private theorem n12508_0_0j4 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12508_valid endpointValue12509_valid endpointPass12508_4
private theorem n12508_0_0j10 : SpanFeatureComponent (atomOwner ⟨12508,by decide⟩) 141 (⟨2320613,3276800,by decide,by decide⟩ : ℚ) (⟨501279029,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12508_valid endpointValue12509_valid endpointPass12508_10
theorem atomReplay12508 : Numerics.SpanFeatureBounds (atomOwner ⟨12508,by decide⟩) (atomSpan ⟨12508,by decide⟩) (atomLeft ⟨12508,by decide⟩) (atomRight ⟨12508,by decide⟩) := by
  have hs : atomSpan ⟨12508,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12508,by decide⟩ = (⟨2320613,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12508,by decide⟩ = (⟨501279029,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12508_0_0j0
  · exact n12508_0_0j1
  · exact n12508_0_0j2
  · exact n12508_0_0j3
  · exact n12508_0_0j4
  · exact n12508_0_0j5
  · exact n12508_0_0j6
  · exact n12508_0_0j7
  · exact n12508_0_0j8
  · exact n12508_0_0j9
  · exact n12508_0_0j10
private theorem n12509_0_0j0 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12509_0_0v (by simp) n12509_0_0t0
private theorem n12509_0_0j1 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12509_0_0v (by simp) n12509_0_0t1
private theorem n12509_0_0j2 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12509_0_0v (by simp) n12509_0_0t2
private theorem n12509_0_0j3 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12509_0_0v (by simp) n12509_0_0t3
private theorem n12509_0_0j5 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12509_0_0v (by simp) n12509_0_0t5
private theorem n12509_0_0j6 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12509_0_0v (fun _ => activeSpan141) n12509_0_0t6
private theorem n12509_0_0j7 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12509_0_0v (by simp) n12509_0_0t7
private theorem n12509_0_0j8 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12509_0_0v (by simp) n12509_0_0t8
private theorem n12509_0_0j9 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12509_0_0v (by simp) n12509_0_0t9
private theorem n12509_0_0j4 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12509_valid endpointValue12510_valid endpointPass12509_4
private theorem n12509_0_0j10 : SpanFeatureComponent (atomOwner ⟨12509,by decide⟩) 141 (⟨501279029,707788800,by decide,by decide⟩ : ℚ) (⟨7832899,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12509_valid endpointValue12510_valid endpointPass12509_10
theorem atomReplay12509 : Numerics.SpanFeatureBounds (atomOwner ⟨12509,by decide⟩) (atomSpan ⟨12509,by decide⟩) (atomLeft ⟨12509,by decide⟩) (atomRight ⟨12509,by decide⟩) := by
  have hs : atomSpan ⟨12509,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12509,by decide⟩ = (⟨501279029,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12509,by decide⟩ = (⟨7832899,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12509_0_0j0
  · exact n12509_0_0j1
  · exact n12509_0_0j2
  · exact n12509_0_0j3
  · exact n12509_0_0j4
  · exact n12509_0_0j5
  · exact n12509_0_0j6
  · exact n12509_0_0j7
  · exact n12509_0_0j8
  · exact n12509_0_0j9
  · exact n12509_0_0j10
private theorem n12510_0_0j0 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12510_0_0v (by simp) n12510_0_0t0
private theorem n12510_0_0j1 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12510_0_0v (by simp) n12510_0_0t1
private theorem n12510_0_0j2 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12510_0_0v (by simp) n12510_0_0t2
private theorem n12510_0_0j3 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12510_0_0v (by simp) n12510_0_0t3
private theorem n12510_0_0j5 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12510_0_0v (by simp) n12510_0_0t5
private theorem n12510_0_0j6 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12510_0_0v (fun _ => activeSpan141) n12510_0_0t6
private theorem n12510_0_0j7 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12510_0_0v (by simp) n12510_0_0t7
private theorem n12510_0_0j8 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12510_0_0v (by simp) n12510_0_0t8
private theorem n12510_0_0j9 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12510_0_0v (by simp) n12510_0_0t9
private theorem n12510_0_0j4 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12510_valid endpointValue12511_valid endpointPass12510_4
private theorem n12510_0_0j10 : SpanFeatureComponent (atomOwner ⟨12510,by decide⟩) 141 (⟨7832899,11059200,by decide,by decide⟩ : ℚ) (⟨18567849,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12510_valid endpointValue12511_valid endpointPass12510_10
theorem atomReplay12510 : Numerics.SpanFeatureBounds (atomOwner ⟨12510,by decide⟩) (atomSpan ⟨12510,by decide⟩) (atomLeft ⟨12510,by decide⟩) (atomRight ⟨12510,by decide⟩) := by
  have hs : atomSpan ⟨12510,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12510,by decide⟩ = (⟨7832899,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12510,by decide⟩ = (⟨18567849,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12510_0_0j0
  · exact n12510_0_0j1
  · exact n12510_0_0j2
  · exact n12510_0_0j3
  · exact n12510_0_0j4
  · exact n12510_0_0j5
  · exact n12510_0_0j6
  · exact n12510_0_0j7
  · exact n12510_0_0j8
  · exact n12510_0_0j9
  · exact n12510_0_0j10
private theorem n12511_0_0j0 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12511_0_0v (by simp) n12511_0_0t0
private theorem n12511_0_0j1 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12511_0_0v (by simp) n12511_0_0t1
private theorem n12511_0_0j2 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12511_0_0v (by simp) n12511_0_0t2
private theorem n12511_0_0j3 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12511_0_0v (by simp) n12511_0_0t3
private theorem n12511_0_0j5 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12511_0_0v (by simp) n12511_0_0t5
private theorem n12511_0_0j6 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12511_0_0v (fun _ => activeSpan141) n12511_0_0t6
private theorem n12511_0_0j7 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12511_0_0v (by simp) n12511_0_0t7
private theorem n12511_0_0j8 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12511_0_0v (by simp) n12511_0_0t8
private theorem n12511_0_0j9 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12511_0_0v (by simp) n12511_0_0t9
private theorem n12511_0_0j4 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12511_valid endpointValue12512_valid endpointPass12511_4
private theorem n12511_0_0j10 : SpanFeatureComponent (atomOwner ⟨12511,by decide⟩) 141 (⟨18567849,26214400,by decide,by decide⟩ : ℚ) (⟨62669773,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12511_valid endpointValue12512_valid endpointPass12511_10
theorem atomReplay12511 : Numerics.SpanFeatureBounds (atomOwner ⟨12511,by decide⟩) (atomSpan ⟨12511,by decide⟩) (atomLeft ⟨12511,by decide⟩) (atomRight ⟨12511,by decide⟩) := by
  have hs : atomSpan ⟨12511,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12511,by decide⟩ = (⟨18567849,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12511,by decide⟩ = (⟨62669773,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12511_0_0j0
  · exact n12511_0_0j1
  · exact n12511_0_0j2
  · exact n12511_0_0j3
  · exact n12511_0_0j4
  · exact n12511_0_0j5
  · exact n12511_0_0j6
  · exact n12511_0_0j7
  · exact n12511_0_0j8
  · exact n12511_0_0j9
  · exact n12511_0_0j10

theorem replayPart390 : CoversIndices AtomReplayed 12480 12512 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12480 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12480
  · intro h
    exact atomReplay12481
  · intro h
    exact atomReplay12482
  · intro h
    exact atomReplay12483
  · intro h
    exact atomReplay12484
  · intro h
    exact atomReplay12485
  · intro h
    exact atomReplay12486
  · intro h
    exact atomReplay12487
  · intro h
    exact atomReplay12488
  · intro h
    exact atomReplay12489
  · intro h
    exact atomReplay12490
  · intro h
    exact atomReplay12491
  · intro h
    exact atomReplay12492
  · intro h
    exact atomReplay12493
  · intro h
    exact atomReplay12494
  · intro h
    exact atomReplay12495
  · intro h
    exact atomReplay12496
  · intro h
    exact atomReplay12497
  · intro h
    exact atomReplay12498
  · intro h
    exact atomReplay12499
  · intro h
    exact atomReplay12500
  · intro h
    exact atomReplay12501
  · intro h
    exact atomReplay12502
  · intro h
    exact atomReplay12503
  · intro h
    exact atomReplay12504
  · intro h
    exact atomReplay12505
  · intro h
    exact atomReplay12506
  · intro h
    exact atomReplay12507
  · intro h
    exact atomReplay12508
  · intro h
    exact atomReplay12509
  · intro h
    exact atomReplay12510
  · intro h
    exact atomReplay12511
end Frankl.CertificateFeature
