import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part267
import Frankl.CertificateFeatureReplay.Part265
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8544_0_0j0 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8544_0_0v (by simp) n8544_0_0t0
private theorem n8544_0_0j1 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8544_0_0v (by simp) n8544_0_0t1
private theorem n8544_0_0j2 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8544_0_0v (by simp) n8544_0_0t2
private theorem n8544_0_0j3 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8544_0_0v (by simp) n8544_0_0t3
private theorem n8544_0_0j5 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8544_0_0v (by simp) n8544_0_0t5
private theorem n8544_0_0j6 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8544_0_0v (fun _ => activeSpan133) n8544_0_0t6
private theorem n8544_0_0j7 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8544_0_0v (by simp) n8544_0_0t7
private theorem n8544_0_0j8 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8544_0_0v (by simp) n8544_0_0t8
private theorem n8544_0_0j9 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8544_0_0v (by simp) n8544_0_0t9
private theorem n8544_0_0j4 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8544_valid endpointValue8545_valid endpointPass8544_4
private theorem n8544_0_0j10 : SpanFeatureComponent (atomOwner ⟨8544,by decide⟩) 133 (⟨17559287,26214400,by decide,by decide⟩ : ℚ) (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8544_valid endpointValue8545_valid endpointPass8544_10
theorem atomReplay8544 : Numerics.SpanFeatureBounds (atomOwner ⟨8544,by decide⟩) (atomSpan ⟨8544,by decide⟩) (atomLeft ⟨8544,by decide⟩) (atomRight ⟨8544,by decide⟩) := by
  have hs : atomSpan ⟨8544,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8544,by decide⟩ = (⟨17559287,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8544,by decide⟩ = (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8544_0_0j0
  · exact n8544_0_0j1
  · exact n8544_0_0j2
  · exact n8544_0_0j3
  · exact n8544_0_0j4
  · exact n8544_0_0j5
  · exact n8544_0_0j6
  · exact n8544_0_0j7
  · exact n8544_0_0j8
  · exact n8544_0_0j9
  · exact n8544_0_0j10
private theorem n8545_0_0j0 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8545_0_0v (by simp) n8545_0_0t0
private theorem n8545_0_0j1 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8545_0_0v (by simp) n8545_0_0t1
private theorem n8545_0_0j2 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8545_0_0v (by simp) n8545_0_0t2
private theorem n8545_0_0j3 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8545_0_0v (by simp) n8545_0_0t3
private theorem n8545_0_0j5 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8545_0_0v (by simp) n8545_0_0t5
private theorem n8545_0_0j6 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8545_0_0v (fun _ => activeSpan133) n8545_0_0t6
private theorem n8545_0_0j7 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8545_0_0v (by simp) n8545_0_0t7
private theorem n8545_0_0j8 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8545_0_0v (by simp) n8545_0_0t8
private theorem n8545_0_0j9 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8545_0_0v (by simp) n8545_0_0t9
private theorem n8545_0_0j4 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8545_valid endpointValue8546_valid endpointPass8545_4
private theorem n8545_0_0j10 : SpanFeatureComponent (atomOwner ⟨8545,by decide⟩) 133 (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) (⟨7407989,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8545_valid endpointValue8546_valid endpointPass8545_10
theorem atomReplay8545 : Numerics.SpanFeatureBounds (atomOwner ⟨8545,by decide⟩) (atomSpan ⟨8545,by decide⟩) (atomLeft ⟨8545,by decide⟩) (atomRight ⟨8545,by decide⟩) := by
  have hs : atomSpan ⟨8545,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8545,by decide⟩ = (⟨3792848633,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8545,by decide⟩ = (⟨7407989,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8545_0_0j0
  · exact n8545_0_0j1
  · exact n8545_0_0j2
  · exact n8545_0_0j3
  · exact n8545_0_0j4
  · exact n8545_0_0j5
  · exact n8545_0_0j6
  · exact n8545_0_0j7
  · exact n8545_0_0j8
  · exact n8545_0_0j9
  · exact n8545_0_0j10
private theorem n8546_0_0j0 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8546_0_0v (by simp) n8546_0_0t0
private theorem n8546_0_0j1 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8546_0_0v (by simp) n8546_0_0t1
private theorem n8546_0_0j2 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8546_0_0v (by simp) n8546_0_0t2
private theorem n8546_0_0j3 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8546_0_0v (by simp) n8546_0_0t3
private theorem n8546_0_0j5 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8546_0_0v (by simp) n8546_0_0t5
private theorem n8546_0_0j6 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8546_0_0v (fun _ => activeSpan133) n8546_0_0t6
private theorem n8546_0_0j7 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8546_0_0v (by simp) n8546_0_0t7
private theorem n8546_0_0j8 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8546_0_0v (by simp) n8546_0_0t8
private theorem n8546_0_0j9 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8546_0_0v (by simp) n8546_0_0t9
private theorem n8546_0_0j4 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8546_valid endpointValue8547_valid endpointPass8546_4
private theorem n8546_0_0j10 : SpanFeatureComponent (atomOwner ⟨8546,by decide⟩) 133 (⟨7407989,11059200,by decide,by decide⟩ : ℚ) (⟨140478933,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8546_valid endpointValue8547_valid endpointPass8546_10
theorem atomReplay8546 : Numerics.SpanFeatureBounds (atomOwner ⟨8546,by decide⟩) (atomSpan ⟨8546,by decide⟩) (atomLeft ⟨8546,by decide⟩) (atomRight ⟨8546,by decide⟩) := by
  have hs : atomSpan ⟨8546,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8546,by decide⟩ = (⟨7407989,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8546,by decide⟩ = (⟨140478933,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8546_0_0j0
  · exact n8546_0_0j1
  · exact n8546_0_0j2
  · exact n8546_0_0j3
  · exact n8546_0_0j4
  · exact n8546_0_0j5
  · exact n8546_0_0j6
  · exact n8546_0_0j7
  · exact n8546_0_0j8
  · exact n8546_0_0j9
  · exact n8546_0_0j10
private theorem n8547_0_0j0 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8547_0_0v (by simp) n8547_0_0t0
private theorem n8547_0_0j1 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8547_0_0v (by simp) n8547_0_0t1
private theorem n8547_0_0j2 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8547_0_0v (by simp) n8547_0_0t2
private theorem n8547_0_0j3 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8547_0_0v (by simp) n8547_0_0t3
private theorem n8547_0_0j5 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8547_0_0v (by simp) n8547_0_0t5
private theorem n8547_0_0j6 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8547_0_0v (fun _ => activeSpan133) n8547_0_0t6
private theorem n8547_0_0j7 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8547_0_0v (by simp) n8547_0_0t7
private theorem n8547_0_0j8 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8547_0_0v (by simp) n8547_0_0t8
private theorem n8547_0_0j9 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8547_0_0v (by simp) n8547_0_0t9
private theorem n8547_0_0j4 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8547_valid endpointValue8548_valid endpointPass8547_4
private theorem n8547_0_0j10 : SpanFeatureComponent (atomOwner ⟨8547,by decide⟩) 133 (⟨140478933,209715200,by decide,by decide⟩ : ℚ) (⟨474121387,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8547_valid endpointValue8548_valid endpointPass8547_10
theorem atomReplay8547 : Numerics.SpanFeatureBounds (atomOwner ⟨8547,by decide⟩) (atomSpan ⟨8547,by decide⟩) (atomLeft ⟨8547,by decide⟩) (atomRight ⟨8547,by decide⟩) := by
  have hs : atomSpan ⟨8547,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8547,by decide⟩ = (⟨140478933,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8547,by decide⟩ = (⟨474121387,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8547_0_0j0
  · exact n8547_0_0j1
  · exact n8547_0_0j2
  · exact n8547_0_0j3
  · exact n8547_0_0j4
  · exact n8547_0_0j5
  · exact n8547_0_0j6
  · exact n8547_0_0j7
  · exact n8547_0_0j8
  · exact n8547_0_0j9
  · exact n8547_0_0j10
private theorem n8548_0_0j0 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8548_0_0v (by simp) n8548_0_0t0
private theorem n8548_0_0j1 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8548_0_0v (by simp) n8548_0_0t1
private theorem n8548_0_0j2 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8548_0_0v (by simp) n8548_0_0t2
private theorem n8548_0_0j3 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8548_0_0v (by simp) n8548_0_0t3
private theorem n8548_0_0j5 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8548_0_0v (by simp) n8548_0_0t5
private theorem n8548_0_0j6 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8548_0_0v (fun _ => activeSpan133) n8548_0_0t6
private theorem n8548_0_0j7 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8548_0_0v (by simp) n8548_0_0t7
private theorem n8548_0_0j8 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8548_0_0v (by simp) n8548_0_0t8
private theorem n8548_0_0j9 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8548_0_0v (by simp) n8548_0_0t9
private theorem n8548_0_0j4 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8548_valid endpointValue8549_valid endpointPass8548_4
private theorem n8548_0_0j10 : SpanFeatureComponent (atomOwner ⟨8548,by decide⟩) 133 (⟨474121387,707788800,by decide,by decide⟩ : ℚ) (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8548_valid endpointValue8549_valid endpointPass8548_10
theorem atomReplay8548 : Numerics.SpanFeatureBounds (atomOwner ⟨8548,by decide⟩) (atomSpan ⟨8548,by decide⟩) (atomLeft ⟨8548,by decide⟩) (atomRight ⟨8548,by decide⟩) := by
  have hs : atomSpan ⟨8548,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8548,by decide⟩ = (⟨474121387,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8548,by decide⟩ = (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8548_0_0j0
  · exact n8548_0_0j1
  · exact n8548_0_0j2
  · exact n8548_0_0j3
  · exact n8548_0_0j4
  · exact n8548_0_0j5
  · exact n8548_0_0j6
  · exact n8548_0_0j7
  · exact n8548_0_0j8
  · exact n8548_0_0j9
  · exact n8548_0_0j10
private theorem n8549_0_0j0 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8549_0_0v (by simp) n8549_0_0t0
private theorem n8549_0_0j1 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8549_0_0v (by simp) n8549_0_0t1
private theorem n8549_0_0j2 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8549_0_0v (by simp) n8549_0_0t2
private theorem n8549_0_0j3 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8549_0_0v (by simp) n8549_0_0t3
private theorem n8549_0_0j5 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8549_0_0v (by simp) n8549_0_0t5
private theorem n8549_0_0j6 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8549_0_0v (fun _ => activeSpan133) n8549_0_0t6
private theorem n8549_0_0j7 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8549_0_0v (by simp) n8549_0_0t7
private theorem n8549_0_0j8 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8549_0_0v (by simp) n8549_0_0t8
private theorem n8549_0_0j9 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8549_0_0v (by simp) n8549_0_0t9
private theorem n8549_0_0j4 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8549_valid endpointValue8550_valid endpointPass8549_4
private theorem n8549_0_0j10 : SpanFeatureComponent (atomOwner ⟨8549,by decide⟩) 133 (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) (⟨2195051,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8549_valid endpointValue8550_valid endpointPass8549_10
theorem atomReplay8549 : Numerics.SpanFeatureBounds (atomOwner ⟨8549,by decide⟩) (atomSpan ⟨8549,by decide⟩) (atomLeft ⟨8549,by decide⟩) (atomRight ⟨8549,by decide⟩) := by
  have hs : atomSpan ⟨8549,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8549,by decide⟩ = (⟨3793010077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8549,by decide⟩ = (⟨2195051,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8549_0_0j0
  · exact n8549_0_0j1
  · exact n8549_0_0j2
  · exact n8549_0_0j3
  · exact n8549_0_0j4
  · exact n8549_0_0j5
  · exact n8549_0_0j6
  · exact n8549_0_0j7
  · exact n8549_0_0j8
  · exact n8549_0_0j9
  · exact n8549_0_0j10
private theorem n8550_0_0j0 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8550_0_0v (by simp) n8550_0_0t0
private theorem n8550_0_0j1 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8550_0_0v (by simp) n8550_0_0t1
private theorem n8550_0_0j2 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8550_0_0v (by simp) n8550_0_0t2
private theorem n8550_0_0j3 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8550_0_0v (by simp) n8550_0_0t3
private theorem n8550_0_0j5 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8550_0_0v (by simp) n8550_0_0t5
private theorem n8550_0_0j6 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8550_0_0v (fun _ => activeSpan133) n8550_0_0t6
private theorem n8550_0_0j7 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8550_0_0v (by simp) n8550_0_0t7
private theorem n8550_0_0j8 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8550_0_0v (by simp) n8550_0_0t8
private theorem n8550_0_0j9 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8550_0_0v (by simp) n8550_0_0t9
private theorem n8550_0_0j4 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8550_valid endpointValue8551_valid endpointPass8550_4
private theorem n8550_0_0j10 : SpanFeatureComponent (atomOwner ⟨8550,by decide⟩) 133 (⟨2195051,3276800,by decide,by decide⟩ : ℚ) (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8550_valid endpointValue8551_valid endpointPass8550_10
theorem atomReplay8550 : Numerics.SpanFeatureBounds (atomOwner ⟨8550,by decide⟩) (atomSpan ⟨8550,by decide⟩) (atomLeft ⟨8550,by decide⟩) (atomRight ⟨8550,by decide⟩) := by
  have hs : atomSpan ⟨8550,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8550,by decide⟩ = (⟨2195051,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8550,by decide⟩ = (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8550_0_0j0
  · exact n8550_0_0j1
  · exact n8550_0_0j2
  · exact n8550_0_0j3
  · exact n8550_0_0j4
  · exact n8550_0_0j5
  · exact n8550_0_0j6
  · exact n8550_0_0j7
  · exact n8550_0_0j8
  · exact n8550_0_0j9
  · exact n8550_0_0j10
private theorem n8551_0_0j0 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8551_0_0v (by simp) n8551_0_0t0
private theorem n8551_0_0j1 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8551_0_0v (by simp) n8551_0_0t1
private theorem n8551_0_0j2 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8551_0_0v (by simp) n8551_0_0t2
private theorem n8551_0_0j3 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8551_0_0v (by simp) n8551_0_0t3
private theorem n8551_0_0j5 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8551_0_0v (by simp) n8551_0_0t5
private theorem n8551_0_0j6 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8551_0_0v (fun _ => activeSpan133) n8551_0_0t6
private theorem n8551_0_0j7 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8551_0_0v (by simp) n8551_0_0t7
private theorem n8551_0_0j8 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8551_0_0v (by simp) n8551_0_0t8
private theorem n8551_0_0j9 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8551_0_0v (by simp) n8551_0_0t9
private theorem n8551_0_0j4 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8551_valid endpointValue8552_valid endpointPass8551_4
private theorem n8551_0_0j10 : SpanFeatureComponent (atomOwner ⟨8551,by decide⟩) 133 (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) (⟨474140177,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8551_valid endpointValue8552_valid endpointPass8551_10
theorem atomReplay8551 : Numerics.SpanFeatureBounds (atomOwner ⟨8551,by decide⟩) (atomSpan ⟨8551,by decide⟩) (atomLeft ⟨8551,by decide⟩) (atomRight ⟨8551,by decide⟩) := by
  have hs : atomSpan ⟨8551,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8551,by decide⟩ = (⟨3793085243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8551,by decide⟩ = (⟨474140177,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8551_0_0j0
  · exact n8551_0_0j1
  · exact n8551_0_0j2
  · exact n8551_0_0j3
  · exact n8551_0_0j4
  · exact n8551_0_0j5
  · exact n8551_0_0j6
  · exact n8551_0_0j7
  · exact n8551_0_0j8
  · exact n8551_0_0j9
  · exact n8551_0_0j10
private theorem n8552_0_0j0 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8552_0_0v (by simp) n8552_0_0t0
private theorem n8552_0_0j1 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8552_0_0v (by simp) n8552_0_0t1
private theorem n8552_0_0j2 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8552_0_0v (by simp) n8552_0_0t2
private theorem n8552_0_0j3 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8552_0_0v (by simp) n8552_0_0t3
private theorem n8552_0_0j5 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8552_0_0v (by simp) n8552_0_0t5
private theorem n8552_0_0j6 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8552_0_0v (fun _ => activeSpan133) n8552_0_0t6
private theorem n8552_0_0j7 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8552_0_0v (by simp) n8552_0_0t7
private theorem n8552_0_0j8 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8552_0_0v (by simp) n8552_0_0t8
private theorem n8552_0_0j9 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8552_0_0v (by simp) n8552_0_0t9
private theorem n8552_0_0j4 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8552_valid endpointValue8553_valid endpointPass8552_4
private theorem n8552_0_0j10 : SpanFeatureComponent (atomOwner ⟨8552,by decide⟩) 133 (⟨474140177,707788800,by decide,by decide⟩ : ℚ) (⟨140487283,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8552_valid endpointValue8553_valid endpointPass8552_10
theorem atomReplay8552 : Numerics.SpanFeatureBounds (atomOwner ⟨8552,by decide⟩) (atomSpan ⟨8552,by decide⟩) (atomLeft ⟨8552,by decide⟩) (atomRight ⟨8552,by decide⟩) := by
  have hs : atomSpan ⟨8552,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8552,by decide⟩ = (⟨474140177,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8552,by decide⟩ = (⟨140487283,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8552_0_0j0
  · exact n8552_0_0j1
  · exact n8552_0_0j2
  · exact n8552_0_0j3
  · exact n8552_0_0j4
  · exact n8552_0_0j5
  · exact n8552_0_0j6
  · exact n8552_0_0j7
  · exact n8552_0_0j8
  · exact n8552_0_0j9
  · exact n8552_0_0j10
private theorem n8553_0_0j0 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8553_0_0v (by simp) n8553_0_0t0
private theorem n8553_0_0j1 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8553_0_0v (by simp) n8553_0_0t1
private theorem n8553_0_0j2 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8553_0_0v (by simp) n8553_0_0t2
private theorem n8553_0_0j3 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8553_0_0v (by simp) n8553_0_0t3
private theorem n8553_0_0j5 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8553_0_0v (by simp) n8553_0_0t5
private theorem n8553_0_0j6 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8553_0_0v (fun _ => activeSpan133) n8553_0_0t6
private theorem n8553_0_0j7 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8553_0_0v (by simp) n8553_0_0t7
private theorem n8553_0_0j8 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8553_0_0v (by simp) n8553_0_0t8
private theorem n8553_0_0j9 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8553_0_0v (by simp) n8553_0_0t9
private theorem n8553_0_0j4 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8553_valid endpointValue8554_valid endpointPass8553_4
private theorem n8553_0_0j10 : SpanFeatureComponent (atomOwner ⟨8553,by decide⟩) 133 (⟨140487283,209715200,by decide,by decide⟩ : ℚ) (⟨115759,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8553_valid endpointValue8554_valid endpointPass8553_10
theorem atomReplay8553 : Numerics.SpanFeatureBounds (atomOwner ⟨8553,by decide⟩) (atomSpan ⟨8553,by decide⟩) (atomLeft ⟨8553,by decide⟩) (atomRight ⟨8553,by decide⟩) := by
  have hs : atomSpan ⟨8553,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8553,by decide⟩ = (⟨140487283,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8553,by decide⟩ = (⟨115759,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8553_0_0j0
  · exact n8553_0_0j1
  · exact n8553_0_0j2
  · exact n8553_0_0j3
  · exact n8553_0_0j4
  · exact n8553_0_0j5
  · exact n8553_0_0j6
  · exact n8553_0_0j7
  · exact n8553_0_0j8
  · exact n8553_0_0j9
  · exact n8553_0_0j10
private theorem n8554_0_0j0 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8554_0_0v (by simp) n8554_0_0t0
private theorem n8554_0_0j1 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8554_0_0v (by simp) n8554_0_0t1
private theorem n8554_0_0j2 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8554_0_0v (by simp) n8554_0_0t2
private theorem n8554_0_0j3 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8554_0_0v (by simp) n8554_0_0t3
private theorem n8554_0_0j5 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8554_0_0v (by simp) n8554_0_0t5
private theorem n8554_0_0j6 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8554_0_0v (fun _ => activeSpan133) n8554_0_0t6
private theorem n8554_0_0j7 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8554_0_0v (by simp) n8554_0_0t7
private theorem n8554_0_0j8 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8554_0_0v (by simp) n8554_0_0t8
private theorem n8554_0_0j9 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8554_0_0v (by simp) n8554_0_0t9
private theorem n8554_0_0j4 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8554_valid endpointValue8555_valid endpointPass8554_4
private theorem n8554_0_0j10 : SpanFeatureComponent (atomOwner ⟨8554,by decide⟩) 133 (⟨115759,172800,by decide,by decide⟩ : ℚ) (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8554_valid endpointValue8555_valid endpointPass8554_10
theorem atomReplay8554 : Numerics.SpanFeatureBounds (atomOwner ⟨8554,by decide⟩) (atomSpan ⟨8554,by decide⟩) (atomLeft ⟨8554,by decide⟩) (atomRight ⟨8554,by decide⟩) := by
  have hs : atomSpan ⟨8554,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8554,by decide⟩ = (⟨115759,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8554,by decide⟩ = (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8554_0_0j0
  · exact n8554_0_0j1
  · exact n8554_0_0j2
  · exact n8554_0_0j3
  · exact n8554_0_0j4
  · exact n8554_0_0j5
  · exact n8554_0_0j6
  · exact n8554_0_0j7
  · exact n8554_0_0j8
  · exact n8554_0_0j9
  · exact n8554_0_0j10
private theorem n8555_0_0j0 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8555_0_0v (by simp) n8555_0_0t0
private theorem n8555_0_0j1 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8555_0_0v (by simp) n8555_0_0t1
private theorem n8555_0_0j2 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8555_0_0v (by simp) n8555_0_0t2
private theorem n8555_0_0j3 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8555_0_0v (by simp) n8555_0_0t3
private theorem n8555_0_0j5 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8555_0_0v (by simp) n8555_0_0t5
private theorem n8555_0_0j6 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8555_0_0v (fun _ => activeSpan133) n8555_0_0t6
private theorem n8555_0_0j7 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8555_0_0v (by simp) n8555_0_0t7
private theorem n8555_0_0j8 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8555_0_0v (by simp) n8555_0_0t8
private theorem n8555_0_0j9 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8555_0_0v (by simp) n8555_0_0t9
private theorem n8555_0_0j4 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8555_valid endpointValue8556_valid endpointPass8555_4
private theorem n8555_0_0j10 : SpanFeatureComponent (atomOwner ⟨8555,by decide⟩) 133 (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) (⟨17561373,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8555_valid endpointValue8556_valid endpointPass8555_10
theorem atomReplay8555 : Numerics.SpanFeatureBounds (atomOwner ⟨8555,by decide⟩) (atomSpan ⟨8555,by decide⟩) (atomLeft ⟨8555,by decide⟩) (atomRight ⟨8555,by decide⟩) := by
  have hs : atomSpan ⟨8555,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8555,by decide⟩ = (⟨3793224223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8555,by decide⟩ = (⟨17561373,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8555_0_0j0
  · exact n8555_0_0j1
  · exact n8555_0_0j2
  · exact n8555_0_0j3
  · exact n8555_0_0j4
  · exact n8555_0_0j5
  · exact n8555_0_0j6
  · exact n8555_0_0j7
  · exact n8555_0_0j8
  · exact n8555_0_0j9
  · exact n8555_0_0j10
private theorem n8556_0_0j0 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8556_0_0v (by simp) n8556_0_0t0
private theorem n8556_0_0j1 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8556_0_0v (by simp) n8556_0_0t1
private theorem n8556_0_0j2 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8556_0_0v (by simp) n8556_0_0t2
private theorem n8556_0_0j3 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8556_0_0v (by simp) n8556_0_0t3
private theorem n8556_0_0j5 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8556_0_0v (by simp) n8556_0_0t5
private theorem n8556_0_0j6 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8556_0_0v (fun _ => activeSpan133) n8556_0_0t6
private theorem n8556_0_0j7 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8556_0_0v (by simp) n8556_0_0t7
private theorem n8556_0_0j8 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8556_0_0v (by simp) n8556_0_0t8
private theorem n8556_0_0j9 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8556_0_0v (by simp) n8556_0_0t9
private theorem n8556_0_0j4 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8556_valid endpointValue8557_valid endpointPass8556_4
private theorem n8556_0_0j10 : SpanFeatureComponent (atomOwner ⟨8556,by decide⟩) 133 (⟨17561373,26214400,by decide,by decide⟩ : ℚ) (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8556_valid endpointValue8557_valid endpointPass8556_10
theorem atomReplay8556 : Numerics.SpanFeatureBounds (atomOwner ⟨8556,by decide⟩) (atomSpan ⟨8556,by decide⟩) (atomLeft ⟨8556,by decide⟩) (atomRight ⟨8556,by decide⟩) := by
  have hs : atomSpan ⟨8556,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8556,by decide⟩ = (⟨17561373,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8556,by decide⟩ = (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8556_0_0j0
  · exact n8556_0_0j1
  · exact n8556_0_0j2
  · exact n8556_0_0j3
  · exact n8556_0_0j4
  · exact n8556_0_0j5
  · exact n8556_0_0j6
  · exact n8556_0_0j7
  · exact n8556_0_0j8
  · exact n8556_0_0j9
  · exact n8556_0_0j10
private theorem n8557_0_0j0 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8557_0_0v (by simp) n8557_0_0t0
private theorem n8557_0_0j1 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8557_0_0v (by simp) n8557_0_0t1
private theorem n8557_0_0j2 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8557_0_0v (by simp) n8557_0_0t2
private theorem n8557_0_0j3 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8557_0_0v (by simp) n8557_0_0t3
private theorem n8557_0_0j5 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8557_0_0v (by simp) n8557_0_0t5
private theorem n8557_0_0j6 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8557_0_0v (fun _ => activeSpan133) n8557_0_0t6
private theorem n8557_0_0j7 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8557_0_0v (by simp) n8557_0_0t7
private theorem n8557_0_0j8 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8557_0_0v (by simp) n8557_0_0t8
private theorem n8557_0_0j9 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8557_0_0v (by simp) n8557_0_0t9
private theorem n8557_0_0j4 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8557_valid endpointValue8558_valid endpointPass8557_4
private theorem n8557_0_0j10 : SpanFeatureComponent (atomOwner ⟨8557,by decide⟩) 133 (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) (⟨59270599,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8557_valid endpointValue8558_valid endpointPass8557_10
theorem atomReplay8557 : Numerics.SpanFeatureBounds (atomOwner ⟨8557,by decide⟩) (atomSpan ⟨8557,by decide⟩) (atomLeft ⟨8557,by decide⟩) (atomRight ⟨8557,by decide⟩) := by
  have hs : atomSpan ⟨8557,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8557,by decide⟩ = (⟨3793287941,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8557,by decide⟩ = (⟨59270599,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8557_0_0j0
  · exact n8557_0_0j1
  · exact n8557_0_0j2
  · exact n8557_0_0j3
  · exact n8557_0_0j4
  · exact n8557_0_0j5
  · exact n8557_0_0j6
  · exact n8557_0_0j7
  · exact n8557_0_0j8
  · exact n8557_0_0j9
  · exact n8557_0_0j10
private theorem n8558_0_0j0 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8558_0_0v (by simp) n8558_0_0t0
private theorem n8558_0_0j1 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8558_0_0v (by simp) n8558_0_0t1
private theorem n8558_0_0j2 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8558_0_0v (by simp) n8558_0_0t2
private theorem n8558_0_0j3 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8558_0_0v (by simp) n8558_0_0t3
private theorem n8558_0_0j5 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8558_0_0v (by simp) n8558_0_0t5
private theorem n8558_0_0j6 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8558_0_0v (fun _ => activeSpan133) n8558_0_0t6
private theorem n8558_0_0j7 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8558_0_0v (by simp) n8558_0_0t7
private theorem n8558_0_0j8 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8558_0_0v (by simp) n8558_0_0t8
private theorem n8558_0_0j9 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8558_0_0v (by simp) n8558_0_0t9
private theorem n8558_0_0j4 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8558_valid endpointValue8559_valid endpointPass8558_4
private theorem n8558_0_0j10 : SpanFeatureComponent (atomOwner ⟨8558,by decide⟩) 133 (⟨59270599,88473600,by decide,by decide⟩ : ℚ) (⟨140494361,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8558_valid endpointValue8559_valid endpointPass8558_10
theorem atomReplay8558 : Numerics.SpanFeatureBounds (atomOwner ⟨8558,by decide⟩) (atomSpan ⟨8558,by decide⟩) (atomLeft ⟨8558,by decide⟩) (atomRight ⟨8558,by decide⟩) := by
  have hs : atomSpan ⟨8558,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8558,by decide⟩ = (⟨59270599,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8558,by decide⟩ = (⟨140494361,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8558_0_0j0
  · exact n8558_0_0j1
  · exact n8558_0_0j2
  · exact n8558_0_0j3
  · exact n8558_0_0j4
  · exact n8558_0_0j5
  · exact n8558_0_0j6
  · exact n8558_0_0j7
  · exact n8558_0_0j8
  · exact n8558_0_0j9
  · exact n8558_0_0j10
private theorem n8559_0_0j0 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8559_0_0v (by simp) n8559_0_0t0
private theorem n8559_0_0j1 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8559_0_0v (by simp) n8559_0_0t1
private theorem n8559_0_0j2 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8559_0_0v (by simp) n8559_0_0t2
private theorem n8559_0_0j3 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8559_0_0v (by simp) n8559_0_0t3
private theorem n8559_0_0j5 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8559_0_0v (by simp) n8559_0_0t5
private theorem n8559_0_0j6 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8559_0_0v (fun _ => activeSpan133) n8559_0_0t6
private theorem n8559_0_0j7 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8559_0_0v (by simp) n8559_0_0t7
private theorem n8559_0_0j8 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8559_0_0v (by simp) n8559_0_0t8
private theorem n8559_0_0j9 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8559_0_0v (by simp) n8559_0_0t9
private theorem n8559_0_0j4 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8559_valid endpointValue8560_valid endpointPass8559_4
private theorem n8559_0_0j10 : SpanFeatureComponent (atomOwner ⟨8559,by decide⟩) 133 (⟨140494361,209715200,by decide,by decide⟩ : ℚ) (⟨474172021,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8559_valid endpointValue8560_valid endpointPass8559_10
theorem atomReplay8559 : Numerics.SpanFeatureBounds (atomOwner ⟨8559,by decide⟩) (atomSpan ⟨8559,by decide⟩) (atomLeft ⟨8559,by decide⟩) (atomRight ⟨8559,by decide⟩) := by
  have hs : atomSpan ⟨8559,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8559,by decide⟩ = (⟨140494361,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8559,by decide⟩ = (⟨474172021,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8559_0_0j0
  · exact n8559_0_0j1
  · exact n8559_0_0j2
  · exact n8559_0_0j3
  · exact n8559_0_0j4
  · exact n8559_0_0j5
  · exact n8559_0_0j6
  · exact n8559_0_0j7
  · exact n8559_0_0j8
  · exact n8559_0_0j9
  · exact n8559_0_0j10
private theorem n8560_0_0j0 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8560_0_0v (by simp) n8560_0_0t0
private theorem n8560_0_0j1 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8560_0_0v (by simp) n8560_0_0t1
private theorem n8560_0_0j2 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8560_0_0v (by simp) n8560_0_0t2
private theorem n8560_0_0j3 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8560_0_0v (by simp) n8560_0_0t3
private theorem n8560_0_0j5 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8560_0_0v (by simp) n8560_0_0t5
private theorem n8560_0_0j6 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8560_0_0v (fun _ => activeSpan133) n8560_0_0t6
private theorem n8560_0_0j7 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8560_0_0v (by simp) n8560_0_0t7
private theorem n8560_0_0j8 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8560_0_0v (by simp) n8560_0_0t8
private theorem n8560_0_0j9 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8560_0_0v (by simp) n8560_0_0t9
private theorem n8560_0_0j4 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8560_valid endpointValue8561_valid endpointPass8560_4
private theorem n8560_0_0j10 : SpanFeatureComponent (atomOwner ⟨8560,by decide⟩) 133 (⟨474172021,707788800,by decide,by decide⟩ : ℚ) (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8560_valid endpointValue8561_valid endpointPass8560_10
theorem atomReplay8560 : Numerics.SpanFeatureBounds (atomOwner ⟨8560,by decide⟩) (atomSpan ⟨8560,by decide⟩) (atomLeft ⟨8560,by decide⟩) (atomRight ⟨8560,by decide⟩) := by
  have hs : atomSpan ⟨8560,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8560,by decide⟩ = (⟨474172021,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8560,by decide⟩ = (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8560_0_0j0
  · exact n8560_0_0j1
  · exact n8560_0_0j2
  · exact n8560_0_0j3
  · exact n8560_0_0j4
  · exact n8560_0_0j5
  · exact n8560_0_0j6
  · exact n8560_0_0j7
  · exact n8560_0_0j8
  · exact n8560_0_0j9
  · exact n8560_0_0j10
private theorem n8561_0_0j0 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8561_0_0v (by simp) n8561_0_0t0
private theorem n8561_0_0j1 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8561_0_0v (by simp) n8561_0_0t1
private theorem n8561_0_0j2 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8561_0_0v (by simp) n8561_0_0t2
private theorem n8561_0_0j3 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8561_0_0v (by simp) n8561_0_0t3
private theorem n8561_0_0j5 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8561_0_0v (by simp) n8561_0_0t5
private theorem n8561_0_0j6 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8561_0_0v (fun _ => activeSpan133) n8561_0_0t6
private theorem n8561_0_0j7 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8561_0_0v (by simp) n8561_0_0t7
private theorem n8561_0_0j8 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8561_0_0v (by simp) n8561_0_0t8
private theorem n8561_0_0j9 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8561_0_0v (by simp) n8561_0_0t9
private theorem n8561_0_0j4 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8561_valid endpointValue8562_valid endpointPass8561_4
private theorem n8561_0_0j10 : SpanFeatureComponent (atomOwner ⟨8561,by decide⟩) 133 (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) (⟨274409,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8561_valid endpointValue8562_valid endpointPass8561_10
theorem atomReplay8561 : Numerics.SpanFeatureBounds (atomOwner ⟨8561,by decide⟩) (atomSpan ⟨8561,by decide⟩) (atomLeft ⟨8561,by decide⟩) (atomRight ⟨8561,by decide⟩) := by
  have hs : atomSpan ⟨8561,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8561,by decide⟩ = (⟨3793403593,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8561,by decide⟩ = (⟨274409,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8561_0_0j0
  · exact n8561_0_0j1
  · exact n8561_0_0j2
  · exact n8561_0_0j3
  · exact n8561_0_0j4
  · exact n8561_0_0j5
  · exact n8561_0_0j6
  · exact n8561_0_0j7
  · exact n8561_0_0j8
  · exact n8561_0_0j9
  · exact n8561_0_0j10
private theorem n8562_0_0j0 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8562_0_0v (by simp) n8562_0_0t0
private theorem n8562_0_0j1 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8562_0_0v (by simp) n8562_0_0t1
private theorem n8562_0_0j2 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8562_0_0v (by simp) n8562_0_0t2
private theorem n8562_0_0j3 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8562_0_0v (by simp) n8562_0_0t3
private theorem n8562_0_0j5 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8562_0_0v (by simp) n8562_0_0t5
private theorem n8562_0_0j6 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8562_0_0v (fun _ => activeSpan133) n8562_0_0t6
private theorem n8562_0_0j7 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8562_0_0v (by simp) n8562_0_0t7
private theorem n8562_0_0j8 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8562_0_0v (by simp) n8562_0_0t8
private theorem n8562_0_0j9 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8562_0_0v (by simp) n8562_0_0t9
private theorem n8562_0_0j4 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8562_valid endpointValue8563_valid endpointPass8562_4
private theorem n8562_0_0j10 : SpanFeatureComponent (atomOwner ⟨8562,by decide⟩) 133 (⟨274409,409600,by decide,by decide⟩ : ℚ) (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8562_valid endpointValue8563_valid endpointPass8562_10
theorem atomReplay8562 : Numerics.SpanFeatureBounds (atomOwner ⟨8562,by decide⟩) (atomSpan ⟨8562,by decide⟩) (atomLeft ⟨8562,by decide⟩) (atomRight ⟨8562,by decide⟩) := by
  have hs : atomSpan ⟨8562,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8562,by decide⟩ = (⟨274409,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8562,by decide⟩ = (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8562_0_0j0
  · exact n8562_0_0j1
  · exact n8562_0_0j2
  · exact n8562_0_0j3
  · exact n8562_0_0j4
  · exact n8562_0_0j5
  · exact n8562_0_0j6
  · exact n8562_0_0j7
  · exact n8562_0_0j8
  · exact n8562_0_0j9
  · exact n8562_0_0j10
private theorem n8563_0_0j0 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8563_0_0v (by simp) n8563_0_0t0
private theorem n8563_0_0j1 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8563_0_0v (by simp) n8563_0_0t1
private theorem n8563_0_0j2 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8563_0_0v (by simp) n8563_0_0t2
private theorem n8563_0_0j3 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8563_0_0v (by simp) n8563_0_0t3
private theorem n8563_0_0j5 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8563_0_0v (by simp) n8563_0_0t5
private theorem n8563_0_0j6 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8563_0_0v (fun _ => activeSpan133) n8563_0_0t6
private theorem n8563_0_0j7 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8563_0_0v (by simp) n8563_0_0t7
private theorem n8563_0_0j8 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8563_0_0v (by simp) n8563_0_0t8
private theorem n8563_0_0j9 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8563_0_0v (by simp) n8563_0_0t9
private theorem n8563_0_0j4 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8563_valid endpointValue8564_valid endpointPass8563_4
private theorem n8563_0_0j10 : SpanFeatureComponent (atomOwner ⟨8563,by decide⟩) 133 (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) (⟨474184979,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8563_valid endpointValue8564_valid endpointPass8563_10
theorem atomReplay8563 : Numerics.SpanFeatureBounds (atomOwner ⟨8563,by decide⟩) (atomSpan ⟨8563,by decide⟩) (atomLeft ⟨8563,by decide⟩) (atomRight ⟨8563,by decide⟩) := by
  have hs : atomSpan ⟨8563,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8563,by decide⟩ = (⟨3793455431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8563,by decide⟩ = (⟨474184979,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8563_0_0j0
  · exact n8563_0_0j1
  · exact n8563_0_0j2
  · exact n8563_0_0j3
  · exact n8563_0_0j4
  · exact n8563_0_0j5
  · exact n8563_0_0j6
  · exact n8563_0_0j7
  · exact n8563_0_0j8
  · exact n8563_0_0j9
  · exact n8563_0_0j10
private theorem n8564_0_0j0 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8564_0_0v (by simp) n8564_0_0t0
private theorem n8564_0_0j1 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8564_0_0v (by simp) n8564_0_0t1
private theorem n8564_0_0j2 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8564_0_0v (by simp) n8564_0_0t2
private theorem n8564_0_0j3 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8564_0_0v (by simp) n8564_0_0t3
private theorem n8564_0_0j5 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8564_0_0v (by simp) n8564_0_0t5
private theorem n8564_0_0j6 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8564_0_0v (fun _ => activeSpan133) n8564_0_0t6
private theorem n8564_0_0j7 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8564_0_0v (by simp) n8564_0_0t7
private theorem n8564_0_0j8 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8564_0_0v (by simp) n8564_0_0t8
private theorem n8564_0_0j9 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8564_0_0v (by simp) n8564_0_0t9
private theorem n8564_0_0j4 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8564_valid endpointValue8565_valid endpointPass8564_4
private theorem n8564_0_0j10 : SpanFeatureComponent (atomOwner ⟨8564,by decide⟩) 133 (⟨474184979,707788800,by decide,by decide⟩ : ℚ) (⟨59273837,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8564_valid endpointValue8565_valid endpointPass8564_10
theorem atomReplay8564 : Numerics.SpanFeatureBounds (atomOwner ⟨8564,by decide⟩) (atomSpan ⟨8564,by decide⟩) (atomLeft ⟨8564,by decide⟩) (atomRight ⟨8564,by decide⟩) := by
  have hs : atomSpan ⟨8564,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8564,by decide⟩ = (⟨474184979,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8564,by decide⟩ = (⟨59273837,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8564_0_0j0
  · exact n8564_0_0j1
  · exact n8564_0_0j2
  · exact n8564_0_0j3
  · exact n8564_0_0j4
  · exact n8564_0_0j5
  · exact n8564_0_0j6
  · exact n8564_0_0j7
  · exact n8564_0_0j8
  · exact n8564_0_0j9
  · exact n8564_0_0j10
private theorem n8565_0_0j0 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8565_0_0v (by simp) n8565_0_0t0
private theorem n8565_0_0j1 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8565_0_0v (by simp) n8565_0_0t1
private theorem n8565_0_0j2 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8565_0_0v (by simp) n8565_0_0t2
private theorem n8565_0_0j3 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8565_0_0v (by simp) n8565_0_0t3
private theorem n8565_0_0j5 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8565_0_0v (by simp) n8565_0_0t5
private theorem n8565_0_0j6 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8565_0_0v (fun _ => activeSpan133) n8565_0_0t6
private theorem n8565_0_0j7 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8565_0_0v (by simp) n8565_0_0t7
private theorem n8565_0_0j8 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8565_0_0v (by simp) n8565_0_0t8
private theorem n8565_0_0j9 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8565_0_0v (by simp) n8565_0_0t9
private theorem n8565_0_0j4 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8565_valid endpointValue8566_valid endpointPass8565_4
private theorem n8565_0_0j10 : SpanFeatureComponent (atomOwner ⟨8565,by decide⟩) 133 (⟨59273837,88473600,by decide,by decide⟩ : ℚ) (⟨17562811,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8565_valid endpointValue8566_valid endpointPass8565_10
theorem atomReplay8565 : Numerics.SpanFeatureBounds (atomOwner ⟨8565,by decide⟩) (atomSpan ⟨8565,by decide⟩) (atomLeft ⟨8565,by decide⟩) (atomRight ⟨8565,by decide⟩) := by
  have hs : atomSpan ⟨8565,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8565,by decide⟩ = (⟨59273837,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8565,by decide⟩ = (⟨17562811,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8565_0_0j0
  · exact n8565_0_0j1
  · exact n8565_0_0j2
  · exact n8565_0_0j3
  · exact n8565_0_0j4
  · exact n8565_0_0j5
  · exact n8565_0_0j6
  · exact n8565_0_0j7
  · exact n8565_0_0j8
  · exact n8565_0_0j9
  · exact n8565_0_0j10
private theorem n8566_0_0j0 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8566_0_0v (by simp) n8566_0_0t0
private theorem n8566_0_0j1 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8566_0_0v (by simp) n8566_0_0t1
private theorem n8566_0_0j2 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8566_0_0v (by simp) n8566_0_0t2
private theorem n8566_0_0j3 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8566_0_0v (by simp) n8566_0_0t3
private theorem n8566_0_0j5 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8566_0_0v (by simp) n8566_0_0t5
private theorem n8566_0_0j6 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8566_0_0v (fun _ => activeSpan133) n8566_0_0t6
private theorem n8566_0_0j7 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8566_0_0v (by simp) n8566_0_0t7
private theorem n8566_0_0j8 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8566_0_0v (by simp) n8566_0_0t8
private theorem n8566_0_0j9 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8566_0_0v (by simp) n8566_0_0t9
private theorem n8566_0_0j4 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8566_valid endpointValue8567_valid endpointPass8566_4
private theorem n8566_0_0j10 : SpanFeatureComponent (atomOwner ⟨8566,by decide⟩) 133 (⟨17562811,26214400,by decide,by decide⟩ : ℚ) (⟨926173,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8566_valid endpointValue8567_valid endpointPass8566_10
theorem atomReplay8566 : Numerics.SpanFeatureBounds (atomOwner ⟨8566,by decide⟩) (atomSpan ⟨8566,by decide⟩) (atomLeft ⟨8566,by decide⟩) (atomRight ⟨8566,by decide⟩) := by
  have hs : atomSpan ⟨8566,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8566,by decide⟩ = (⟨17562811,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8566,by decide⟩ = (⟨926173,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8566_0_0j0
  · exact n8566_0_0j1
  · exact n8566_0_0j2
  · exact n8566_0_0j3
  · exact n8566_0_0j4
  · exact n8566_0_0j5
  · exact n8566_0_0j6
  · exact n8566_0_0j7
  · exact n8566_0_0j8
  · exact n8566_0_0j9
  · exact n8566_0_0j10
private theorem n8567_0_0j0 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8567_0_0v (by simp) n8567_0_0t0
private theorem n8567_0_0j1 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8567_0_0v (by simp) n8567_0_0t1
private theorem n8567_0_0j2 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8567_0_0v (by simp) n8567_0_0t2
private theorem n8567_0_0j3 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8567_0_0v (by simp) n8567_0_0t3
private theorem n8567_0_0j5 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8567_0_0v (by simp) n8567_0_0t5
private theorem n8567_0_0j6 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8567_0_0v (fun _ => activeSpan133) n8567_0_0t6
private theorem n8567_0_0j7 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8567_0_0v (by simp) n8567_0_0t7
private theorem n8567_0_0j8 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8567_0_0v (by simp) n8567_0_0t8
private theorem n8567_0_0j9 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8567_0_0v (by simp) n8567_0_0t9
private theorem n8567_0_0j4 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8567_valid endpointValue8568_valid endpointPass8567_4
private theorem n8567_0_0j10 : SpanFeatureComponent (atomOwner ⟨8567,by decide⟩) 133 (⟨926173,1382400,by decide,by decide⟩ : ℚ) (⟨474204727,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8567_valid endpointValue8568_valid endpointPass8567_10
theorem atomReplay8567 : Numerics.SpanFeatureBounds (atomOwner ⟨8567,by decide⟩) (atomSpan ⟨8567,by decide⟩) (atomLeft ⟨8567,by decide⟩) (atomRight ⟨8567,by decide⟩) := by
  have hs : atomSpan ⟨8567,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8567,by decide⟩ = (⟨926173,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8567,by decide⟩ = (⟨474204727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8567_0_0j0
  · exact n8567_0_0j1
  · exact n8567_0_0j2
  · exact n8567_0_0j3
  · exact n8567_0_0j4
  · exact n8567_0_0j5
  · exact n8567_0_0j6
  · exact n8567_0_0j7
  · exact n8567_0_0j8
  · exact n8567_0_0j9
  · exact n8567_0_0j10
private theorem n8568_0_0j0 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8568_0_0v (by simp) n8568_0_0t0
private theorem n8568_0_0j1 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8568_0_0v (by simp) n8568_0_0t1
private theorem n8568_0_0j2 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8568_0_0v (by simp) n8568_0_0t2
private theorem n8568_0_0j3 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8568_0_0v (by simp) n8568_0_0t3
private theorem n8568_0_0j5 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8568_0_0v (by simp) n8568_0_0t5
private theorem n8568_0_0j6 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8568_0_0v (fun _ => activeSpan133) n8568_0_0t6
private theorem n8568_0_0j7 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8568_0_0v (by simp) n8568_0_0t7
private theorem n8568_0_0j8 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8568_0_0v (by simp) n8568_0_0t8
private theorem n8568_0_0j9 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8568_0_0v (by simp) n8568_0_0t9
private theorem n8568_0_0j4 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8568_valid endpointValue8569_valid endpointPass8568_4
private theorem n8568_0_0j10 : SpanFeatureComponent (atomOwner ⟨8568,by decide⟩) 133 (⟨474204727,707788800,by decide,by decide⟩ : ℚ) (⟨2195409,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8568_valid endpointValue8569_valid endpointPass8568_10
theorem atomReplay8568 : Numerics.SpanFeatureBounds (atomOwner ⟨8568,by decide⟩) (atomSpan ⟨8568,by decide⟩) (atomLeft ⟨8568,by decide⟩) (atomRight ⟨8568,by decide⟩) := by
  have hs : atomSpan ⟨8568,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8568,by decide⟩ = (⟨474204727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8568,by decide⟩ = (⟨2195409,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8568_0_0j0
  · exact n8568_0_0j1
  · exact n8568_0_0j2
  · exact n8568_0_0j3
  · exact n8568_0_0j4
  · exact n8568_0_0j5
  · exact n8568_0_0j6
  · exact n8568_0_0j7
  · exact n8568_0_0j8
  · exact n8568_0_0j9
  · exact n8568_0_0j10
private theorem n8569_0_0j0 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8569_0_0v (by simp) n8569_0_0t0
private theorem n8569_0_0j1 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8569_0_0v (by simp) n8569_0_0t1
private theorem n8569_0_0j2 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8569_0_0v (by simp) n8569_0_0t2
private theorem n8569_0_0j3 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8569_0_0v (by simp) n8569_0_0t3
private theorem n8569_0_0j5 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8569_0_0v (by simp) n8569_0_0t5
private theorem n8569_0_0j6 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8569_0_0v (fun _ => activeSpan133) n8569_0_0t6
private theorem n8569_0_0j7 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8569_0_0v (by simp) n8569_0_0t7
private theorem n8569_0_0j8 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8569_0_0v (by simp) n8569_0_0t8
private theorem n8569_0_0j9 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8569_0_0v (by simp) n8569_0_0t9
private theorem n8569_0_0j4 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8569_valid endpointValue8570_valid endpointPass8569_4
private theorem n8569_0_0j10 : SpanFeatureComponent (atomOwner ⟨8569,by decide⟩) 133 (⟨2195409,3276800,by decide,by decide⟩ : ℚ) (⟨7409593,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8569_valid endpointValue8570_valid endpointPass8569_10
theorem atomReplay8569 : Numerics.SpanFeatureBounds (atomOwner ⟨8569,by decide⟩) (atomSpan ⟨8569,by decide⟩) (atomLeft ⟨8569,by decide⟩) (atomRight ⟨8569,by decide⟩) := by
  have hs : atomSpan ⟨8569,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8569,by decide⟩ = (⟨2195409,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8569,by decide⟩ = (⟨7409593,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8569_0_0j0
  · exact n8569_0_0j1
  · exact n8569_0_0j2
  · exact n8569_0_0j3
  · exact n8569_0_0j4
  · exact n8569_0_0j5
  · exact n8569_0_0j6
  · exact n8569_0_0j7
  · exact n8569_0_0j8
  · exact n8569_0_0j9
  · exact n8569_0_0j10
private theorem n8570_0_0j0 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8570_0_0v (by simp) n8570_0_0t0
private theorem n8570_0_0j1 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8570_0_0v (by simp) n8570_0_0t1
private theorem n8570_0_0j2 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8570_0_0v (by simp) n8570_0_0t2
private theorem n8570_0_0j3 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8570_0_0v (by simp) n8570_0_0t3
private theorem n8570_0_0j5 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8570_0_0v (by simp) n8570_0_0t5
private theorem n8570_0_0j6 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8570_0_0v (fun _ => activeSpan133) n8570_0_0t6
private theorem n8570_0_0j7 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8570_0_0v (by simp) n8570_0_0t7
private theorem n8570_0_0j8 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8570_0_0v (by simp) n8570_0_0t8
private theorem n8570_0_0j9 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8570_0_0v (by simp) n8570_0_0t9
private theorem n8570_0_0j4 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8570_valid endpointValue8571_valid endpointPass8570_4
private theorem n8570_0_0j10 : SpanFeatureComponent (atomOwner ⟨8570,by decide⟩) 133 (⟨7409593,11059200,by decide,by decide⟩ : ℚ) (⟨67,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8570_valid endpointValue8571_valid endpointPass8570_10
theorem atomReplay8570 : Numerics.SpanFeatureBounds (atomOwner ⟨8570,by decide⟩) (atomSpan ⟨8570,by decide⟩) (atomLeft ⟨8570,by decide⟩) (atomRight ⟨8570,by decide⟩) := by
  have hs : atomSpan ⟨8570,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8570,by decide⟩ = (⟨7409593,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8570,by decide⟩ = (⟨67,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8570_0_0j0
  · exact n8570_0_0j1
  · exact n8570_0_0j2
  · exact n8570_0_0j3
  · exact n8570_0_0j4
  · exact n8570_0_0j5
  · exact n8570_0_0j6
  · exact n8570_0_0j7
  · exact n8570_0_0j8
  · exact n8570_0_0j9
  · exact n8570_0_0j10
private theorem n8571_0_0j0 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8571_0_0v (by simp) n8571_0_0t0
private theorem n8571_0_0j1 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8571_0_0v (by simp) n8571_0_0t1
private theorem n8571_0_0j2 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8571_0_0v (by simp) n8571_0_0t2
private theorem n8571_0_0j3 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8571_0_0v (by simp) n8571_0_0t3
private theorem n8571_0_0j5 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8571_0_0v (by simp) n8571_0_0t5
private theorem n8571_0_0j6 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8571_0_0v (fun _ => activeSpan134) n8571_0_0t6
private theorem n8571_0_0j7 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8571_0_0v (by simp) n8571_0_0t7
private theorem n8571_0_0j8 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8571_0_0v (by simp) n8571_0_0t8
private theorem n8571_0_0j9 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8571_0_0v (by simp) n8571_0_0t9
private theorem n8571_0_0j4 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8571_valid endpointValue8572_valid endpointPass8571_4
private theorem n8571_0_0j10 : SpanFeatureComponent (atomOwner ⟨8571,by decide⟩) 134 (⟨67,100,by decide,by decide⟩ : ℚ) (⟨1481947,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8571_valid endpointValue8572_valid endpointPass8571_10
theorem atomReplay8571 : Numerics.SpanFeatureBounds (atomOwner ⟨8571,by decide⟩) (atomSpan ⟨8571,by decide⟩) (atomLeft ⟨8571,by decide⟩) (atomRight ⟨8571,by decide⟩) := by
  have hs : atomSpan ⟨8571,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8571,by decide⟩ = (⟨67,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8571,by decide⟩ = (⟨1481947,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8571_0_0j0
  · exact n8571_0_0j1
  · exact n8571_0_0j2
  · exact n8571_0_0j3
  · exact n8571_0_0j4
  · exact n8571_0_0j5
  · exact n8571_0_0j6
  · exact n8571_0_0j7
  · exact n8571_0_0j8
  · exact n8571_0_0j9
  · exact n8571_0_0j10
private theorem n8572_0_0j0 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8572_0_0v (by simp) n8572_0_0t0
private theorem n8572_0_0j1 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8572_0_0v (by simp) n8572_0_0t1
private theorem n8572_0_0j2 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8572_0_0v (by simp) n8572_0_0t2
private theorem n8572_0_0j3 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8572_0_0v (by simp) n8572_0_0t3
private theorem n8572_0_0j5 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8572_0_0v (by simp) n8572_0_0t5
private theorem n8572_0_0j6 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8572_0_0v (fun _ => activeSpan134) n8572_0_0t6
private theorem n8572_0_0j7 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8572_0_0v (by simp) n8572_0_0t7
private theorem n8572_0_0j8 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8572_0_0v (by simp) n8572_0_0t8
private theorem n8572_0_0j9 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8572_0_0v (by simp) n8572_0_0t9
private theorem n8572_0_0j4 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8572_valid endpointValue8573_valid endpointPass8572_4
private theorem n8572_0_0j10 : SpanFeatureComponent (atomOwner ⟨8572,by decide⟩) 134 (⟨1481947,2211840,by decide,by decide⟩ : ℚ) (⟨2195503,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8572_valid endpointValue8573_valid endpointPass8572_10
theorem atomReplay8572 : Numerics.SpanFeatureBounds (atomOwner ⟨8572,by decide⟩) (atomSpan ⟨8572,by decide⟩) (atomLeft ⟨8572,by decide⟩) (atomRight ⟨8572,by decide⟩) := by
  have hs : atomSpan ⟨8572,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8572,by decide⟩ = (⟨1481947,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8572,by decide⟩ = (⟨2195503,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8572_0_0j0
  · exact n8572_0_0j1
  · exact n8572_0_0j2
  · exact n8572_0_0j3
  · exact n8572_0_0j4
  · exact n8572_0_0j5
  · exact n8572_0_0j6
  · exact n8572_0_0j7
  · exact n8572_0_0j8
  · exact n8572_0_0j9
  · exact n8572_0_0j10
private theorem n8573_0_0j0 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8573_0_0v (by simp) n8573_0_0t0
private theorem n8573_0_0j1 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8573_0_0v (by simp) n8573_0_0t1
private theorem n8573_0_0j2 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8573_0_0v (by simp) n8573_0_0t2
private theorem n8573_0_0j3 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8573_0_0v (by simp) n8573_0_0t3
private theorem n8573_0_0j5 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8573_0_0v (by simp) n8573_0_0t5
private theorem n8573_0_0j6 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8573_0_0v (fun _ => activeSpan134) n8573_0_0t6
private theorem n8573_0_0j7 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8573_0_0v (by simp) n8573_0_0t7
private theorem n8573_0_0j8 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8573_0_0v (by simp) n8573_0_0t8
private theorem n8573_0_0j9 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8573_0_0v (by simp) n8573_0_0t9
private theorem n8573_0_0j4 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8573_valid endpointValue8574_valid endpointPass8573_4
private theorem n8573_0_0j10 : SpanFeatureComponent (atomOwner ⟨8573,by decide⟩) 134 (⟨2195503,3276800,by decide,by decide⟩ : ℚ) (⟨94846453,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8573_valid endpointValue8574_valid endpointPass8573_10
theorem atomReplay8573 : Numerics.SpanFeatureBounds (atomOwner ⟨8573,by decide⟩) (atomSpan ⟨8573,by decide⟩) (atomLeft ⟨8573,by decide⟩) (atomRight ⟨8573,by decide⟩) := by
  have hs : atomSpan ⟨8573,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8573,by decide⟩ = (⟨2195503,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8573,by decide⟩ = (⟨94846453,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8573_0_0j0
  · exact n8573_0_0j1
  · exact n8573_0_0j2
  · exact n8573_0_0j3
  · exact n8573_0_0j4
  · exact n8573_0_0j5
  · exact n8573_0_0j6
  · exact n8573_0_0j7
  · exact n8573_0_0j8
  · exact n8573_0_0j9
  · exact n8573_0_0j10
private theorem n8574_0_0j0 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8574_0_0v (by simp) n8574_0_0t0
private theorem n8574_0_0j1 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8574_0_0v (by simp) n8574_0_0t1
private theorem n8574_0_0j2 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8574_0_0v (by simp) n8574_0_0t2
private theorem n8574_0_0j3 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8574_0_0v (by simp) n8574_0_0t3
private theorem n8574_0_0j5 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8574_0_0v (by simp) n8574_0_0t5
private theorem n8574_0_0j6 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8574_0_0v (fun _ => activeSpan134) n8574_0_0t6
private theorem n8574_0_0j7 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8574_0_0v (by simp) n8574_0_0t7
private theorem n8574_0_0j8 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8574_0_0v (by simp) n8574_0_0t8
private theorem n8574_0_0j9 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8574_0_0v (by simp) n8574_0_0t9
private theorem n8574_0_0j4 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8574_valid endpointValue8575_valid endpointPass8574_4
private theorem n8574_0_0j10 : SpanFeatureComponent (atomOwner ⟨8574,by decide⟩) 134 (⟨94846453,141557760,by decide,by decide⟩ : ℚ) (⟨926243,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8574_valid endpointValue8575_valid endpointPass8574_10
theorem atomReplay8574 : Numerics.SpanFeatureBounds (atomOwner ⟨8574,by decide⟩) (atomSpan ⟨8574,by decide⟩) (atomLeft ⟨8574,by decide⟩) (atomRight ⟨8574,by decide⟩) := by
  have hs : atomSpan ⟨8574,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8574,by decide⟩ = (⟨94846453,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8574,by decide⟩ = (⟨926243,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8574_0_0j0
  · exact n8574_0_0j1
  · exact n8574_0_0j2
  · exact n8574_0_0j3
  · exact n8574_0_0j4
  · exact n8574_0_0j5
  · exact n8574_0_0j6
  · exact n8574_0_0j7
  · exact n8574_0_0j8
  · exact n8574_0_0j9
  · exact n8574_0_0j10
private theorem n8575_0_0j0 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8575_0_0v (by simp) n8575_0_0t0
private theorem n8575_0_0j1 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8575_0_0v (by simp) n8575_0_0t1
private theorem n8575_0_0j2 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8575_0_0v (by simp) n8575_0_0t2
private theorem n8575_0_0j3 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8575_0_0v (by simp) n8575_0_0t3
private theorem n8575_0_0j5 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8575_0_0v (by simp) n8575_0_0t5
private theorem n8575_0_0j6 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8575_0_0v (fun _ => activeSpan134) n8575_0_0t6
private theorem n8575_0_0j7 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8575_0_0v (by simp) n8575_0_0t7
private theorem n8575_0_0j8 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8575_0_0v (by simp) n8575_0_0t8
private theorem n8575_0_0j9 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8575_0_0v (by simp) n8575_0_0t9
private theorem n8575_0_0j4 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8575_valid endpointValue8576_valid endpointPass8575_4
private theorem n8575_0_0j10 : SpanFeatureComponent (atomOwner ⟨8575,by decide⟩) 134 (⟨926243,1382400,by decide,by decide⟩ : ℚ) (⟨3512897,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8575_valid endpointValue8576_valid endpointPass8575_10
theorem atomReplay8575 : Numerics.SpanFeatureBounds (atomOwner ⟨8575,by decide⟩) (atomSpan ⟨8575,by decide⟩) (atomLeft ⟨8575,by decide⟩) (atomRight ⟨8575,by decide⟩) := by
  have hs : atomSpan ⟨8575,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8575,by decide⟩ = (⟨926243,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8575,by decide⟩ = (⟨3512897,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8575_0_0j0
  · exact n8575_0_0j1
  · exact n8575_0_0j2
  · exact n8575_0_0j3
  · exact n8575_0_0j4
  · exact n8575_0_0j5
  · exact n8575_0_0j6
  · exact n8575_0_0j7
  · exact n8575_0_0j8
  · exact n8575_0_0j9
  · exact n8575_0_0j10

theorem replayPart267 : CoversIndices AtomReplayed 8544 8576 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8544 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8544
  · intro h
    exact atomReplay8545
  · intro h
    exact atomReplay8546
  · intro h
    exact atomReplay8547
  · intro h
    exact atomReplay8548
  · intro h
    exact atomReplay8549
  · intro h
    exact atomReplay8550
  · intro h
    exact atomReplay8551
  · intro h
    exact atomReplay8552
  · intro h
    exact atomReplay8553
  · intro h
    exact atomReplay8554
  · intro h
    exact atomReplay8555
  · intro h
    exact atomReplay8556
  · intro h
    exact atomReplay8557
  · intro h
    exact atomReplay8558
  · intro h
    exact atomReplay8559
  · intro h
    exact atomReplay8560
  · intro h
    exact atomReplay8561
  · intro h
    exact atomReplay8562
  · intro h
    exact atomReplay8563
  · intro h
    exact atomReplay8564
  · intro h
    exact atomReplay8565
  · intro h
    exact atomReplay8566
  · intro h
    exact atomReplay8567
  · intro h
    exact atomReplay8568
  · intro h
    exact atomReplay8569
  · intro h
    exact atomReplay8570
  · intro h
    exact atomReplay8571
  · intro h
    exact atomReplay8572
  · intro h
    exact atomReplay8573
  · intro h
    exact atomReplay8574
  · intro h
    exact atomReplay8575
end Frankl.CertificateFeature
