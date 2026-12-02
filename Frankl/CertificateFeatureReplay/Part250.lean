import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part250
import Frankl.CertificateFeatureReplay.Part248
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8000_0_0j0 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8000_0_0v (by simp) n8000_0_0t0
private theorem n8000_0_0j1 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8000_0_0v (by simp) n8000_0_0t1
private theorem n8000_0_0j2 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8000_0_0v (by simp) n8000_0_0t2
private theorem n8000_0_0j3 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8000_0_0v (by simp) n8000_0_0t3
private theorem n8000_0_0j5 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8000_0_0v (by simp) n8000_0_0t5
private theorem n8000_0_0j6 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8000_0_0v (fun _ => activeSpan133) n8000_0_0t6
private theorem n8000_0_0j7 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8000_0_0v (by simp) n8000_0_0t7
private theorem n8000_0_0j8 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8000_0_0v (by simp) n8000_0_0t8
private theorem n8000_0_0j9 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8000_0_0v (by simp) n8000_0_0t9
private theorem n8000_0_0j4 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8000_valid endpointValue8001_valid endpointPass8000_4
private theorem n8000_0_0j10 : SpanFeatureComponent (atomOwner ⟨8000,by decide⟩) 133 (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) (⟨17439623,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8000_valid endpointValue8001_valid endpointPass8000_10
theorem atomReplay8000 : Numerics.SpanFeatureBounds (atomOwner ⟨8000,by decide⟩) (atomSpan ⟨8000,by decide⟩) (atomLeft ⟨8000,by decide⟩) (atomRight ⟨8000,by decide⟩) := by
  have hs : atomSpan ⟨8000,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8000,by decide⟩ = (⟨3766905523,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8000,by decide⟩ = (⟨17439623,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8000_0_0j0
  · exact n8000_0_0j1
  · exact n8000_0_0j2
  · exact n8000_0_0j3
  · exact n8000_0_0j4
  · exact n8000_0_0j5
  · exact n8000_0_0j6
  · exact n8000_0_0j7
  · exact n8000_0_0j8
  · exact n8000_0_0j9
  · exact n8000_0_0j10
private theorem n8001_0_0j0 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8001_0_0v (by simp) n8001_0_0t0
private theorem n8001_0_0j1 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8001_0_0v (by simp) n8001_0_0t1
private theorem n8001_0_0j2 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8001_0_0v (by simp) n8001_0_0t2
private theorem n8001_0_0j3 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8001_0_0v (by simp) n8001_0_0t3
private theorem n8001_0_0j5 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8001_0_0v (by simp) n8001_0_0t5
private theorem n8001_0_0j6 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8001_0_0v (fun _ => activeSpan133) n8001_0_0t6
private theorem n8001_0_0j7 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8001_0_0v (by simp) n8001_0_0t7
private theorem n8001_0_0j8 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8001_0_0v (by simp) n8001_0_0t8
private theorem n8001_0_0j9 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8001_0_0v (by simp) n8001_0_0t9
private theorem n8001_0_0j4 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8001_valid endpointValue8002_valid endpointPass8001_4
private theorem n8001_0_0j10 : SpanFeatureComponent (atomOwner ⟨8001,by decide⟩) 133 (⟨17439623,26214400,by decide,by decide⟩ : ℚ) (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8001_valid endpointValue8002_valid endpointPass8001_10
theorem atomReplay8001 : Numerics.SpanFeatureBounds (atomOwner ⟨8001,by decide⟩) (atomSpan ⟨8001,by decide⟩) (atomLeft ⟨8001,by decide⟩) (atomRight ⟨8001,by decide⟩) := by
  have hs : atomSpan ⟨8001,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8001,by decide⟩ = (⟨17439623,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8001,by decide⟩ = (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8001_0_0j0
  · exact n8001_0_0j1
  · exact n8001_0_0j2
  · exact n8001_0_0j3
  · exact n8001_0_0j4
  · exact n8001_0_0j5
  · exact n8001_0_0j6
  · exact n8001_0_0j7
  · exact n8001_0_0j8
  · exact n8001_0_0j9
  · exact n8001_0_0j10
private theorem n8002_0_0j0 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8002_0_0v (by simp) n8002_0_0t0
private theorem n8002_0_0j1 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8002_0_0v (by simp) n8002_0_0t1
private theorem n8002_0_0j2 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8002_0_0v (by simp) n8002_0_0t2
private theorem n8002_0_0j3 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8002_0_0v (by simp) n8002_0_0t3
private theorem n8002_0_0j5 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8002_0_0v (by simp) n8002_0_0t5
private theorem n8002_0_0j6 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8002_0_0v (fun _ => activeSpan133) n8002_0_0t6
private theorem n8002_0_0j7 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8002_0_0v (by simp) n8002_0_0t7
private theorem n8002_0_0j8 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8002_0_0v (by simp) n8002_0_0t8
private theorem n8002_0_0j9 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8002_0_0v (by simp) n8002_0_0t9
private theorem n8002_0_0j4 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8002_valid endpointValue8003_valid endpointPass8002_4
private theorem n8002_0_0j10 : SpanFeatureComponent (atomOwner ⟨8002,by decide⟩) 133 (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) (⟨7357553,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8002_valid endpointValue8003_valid endpointPass8002_10
theorem atomReplay8002 : Numerics.SpanFeatureBounds (atomOwner ⟨8002,by decide⟩) (atomSpan ⟨8002,by decide⟩) (atomLeft ⟨8002,by decide⟩) (atomRight ⟨8002,by decide⟩) := by
  have hs : atomSpan ⟨8002,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8002,by decide⟩ = (⟨3767012441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8002,by decide⟩ = (⟨7357553,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8002_0_0j0
  · exact n8002_0_0j1
  · exact n8002_0_0j2
  · exact n8002_0_0j3
  · exact n8002_0_0j4
  · exact n8002_0_0j5
  · exact n8002_0_0j6
  · exact n8002_0_0j7
  · exact n8002_0_0j8
  · exact n8002_0_0j9
  · exact n8002_0_0j10
private theorem n8003_0_0j0 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8003_0_0v (by simp) n8003_0_0t0
private theorem n8003_0_0j1 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8003_0_0v (by simp) n8003_0_0t1
private theorem n8003_0_0j2 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8003_0_0v (by simp) n8003_0_0t2
private theorem n8003_0_0j3 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8003_0_0v (by simp) n8003_0_0t3
private theorem n8003_0_0j5 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8003_0_0v (by simp) n8003_0_0t5
private theorem n8003_0_0j6 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8003_0_0v (fun _ => activeSpan133) n8003_0_0t6
private theorem n8003_0_0j7 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8003_0_0v (by simp) n8003_0_0t7
private theorem n8003_0_0j8 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8003_0_0v (by simp) n8003_0_0t8
private theorem n8003_0_0j9 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8003_0_0v (by simp) n8003_0_0t9
private theorem n8003_0_0j4 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8003_valid endpointValue8004_valid endpointPass8003_4
private theorem n8003_0_0j10 : SpanFeatureComponent (atomOwner ⟨8003,by decide⟩) 133 (⟨7357553,11059200,by decide,by decide⟩ : ℚ) (⟨139523061,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8003_valid endpointValue8004_valid endpointPass8003_10
theorem atomReplay8003 : Numerics.SpanFeatureBounds (atomOwner ⟨8003,by decide⟩) (atomSpan ⟨8003,by decide⟩) (atomLeft ⟨8003,by decide⟩) (atomRight ⟨8003,by decide⟩) := by
  have hs : atomSpan ⟨8003,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8003,by decide⟩ = (⟨7357553,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8003,by decide⟩ = (⟨139523061,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8003_0_0j0
  · exact n8003_0_0j1
  · exact n8003_0_0j2
  · exact n8003_0_0j3
  · exact n8003_0_0j4
  · exact n8003_0_0j5
  · exact n8003_0_0j6
  · exact n8003_0_0j7
  · exact n8003_0_0j8
  · exact n8003_0_0j9
  · exact n8003_0_0j10
private theorem n8004_0_0j0 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8004_0_0v (by simp) n8004_0_0t0
private theorem n8004_0_0j1 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8004_0_0v (by simp) n8004_0_0t1
private theorem n8004_0_0j2 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8004_0_0v (by simp) n8004_0_0t2
private theorem n8004_0_0j3 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8004_0_0v (by simp) n8004_0_0t3
private theorem n8004_0_0j5 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8004_0_0v (by simp) n8004_0_0t5
private theorem n8004_0_0j6 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8004_0_0v (fun _ => activeSpan133) n8004_0_0t6
private theorem n8004_0_0j7 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8004_0_0v (by simp) n8004_0_0t7
private theorem n8004_0_0j8 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8004_0_0v (by simp) n8004_0_0t8
private theorem n8004_0_0j9 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8004_0_0v (by simp) n8004_0_0t9
private theorem n8004_0_0j4 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8004_valid endpointValue8005_valid endpointPass8004_4
private theorem n8004_0_0j10 : SpanFeatureComponent (atomOwner ⟨8004,by decide⟩) 133 (⟨139523061,209715200,by decide,by decide⟩ : ℚ) (⟨470897371,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8004_valid endpointValue8005_valid endpointPass8004_10
theorem atomReplay8004 : Numerics.SpanFeatureBounds (atomOwner ⟨8004,by decide⟩) (atomSpan ⟨8004,by decide⟩) (atomLeft ⟨8004,by decide⟩) (atomRight ⟨8004,by decide⟩) := by
  have hs : atomSpan ⟨8004,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8004,by decide⟩ = (⟨139523061,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8004,by decide⟩ = (⟨470897371,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8004_0_0j0
  · exact n8004_0_0j1
  · exact n8004_0_0j2
  · exact n8004_0_0j3
  · exact n8004_0_0j4
  · exact n8004_0_0j5
  · exact n8004_0_0j6
  · exact n8004_0_0j7
  · exact n8004_0_0j8
  · exact n8004_0_0j9
  · exact n8004_0_0j10
private theorem n8005_0_0j0 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8005_0_0v (by simp) n8005_0_0t0
private theorem n8005_0_0j1 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8005_0_0v (by simp) n8005_0_0t1
private theorem n8005_0_0j2 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8005_0_0v (by simp) n8005_0_0t2
private theorem n8005_0_0j3 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8005_0_0v (by simp) n8005_0_0t3
private theorem n8005_0_0j5 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8005_0_0v (by simp) n8005_0_0t5
private theorem n8005_0_0j6 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8005_0_0v (fun _ => activeSpan133) n8005_0_0t6
private theorem n8005_0_0j7 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8005_0_0v (by simp) n8005_0_0t7
private theorem n8005_0_0j8 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8005_0_0v (by simp) n8005_0_0t8
private theorem n8005_0_0j9 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8005_0_0v (by simp) n8005_0_0t9
private theorem n8005_0_0j4 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8005_valid endpointValue8006_valid endpointPass8005_4
private theorem n8005_0_0j10 : SpanFeatureComponent (atomOwner ⟨8005,by decide⟩) 133 (⟨470897371,707788800,by decide,by decide⟩ : ℚ) (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8005_valid endpointValue8006_valid endpointPass8005_10
theorem atomReplay8005 : Numerics.SpanFeatureBounds (atomOwner ⟨8005,by decide⟩) (atomSpan ⟨8005,by decide⟩) (atomLeft ⟨8005,by decide⟩) (atomRight ⟨8005,by decide⟩) := by
  have hs : atomSpan ⟨8005,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8005,by decide⟩ = (⟨470897371,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8005,by decide⟩ = (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8005_0_0j0
  · exact n8005_0_0j1
  · exact n8005_0_0j2
  · exact n8005_0_0j3
  · exact n8005_0_0j4
  · exact n8005_0_0j5
  · exact n8005_0_0j6
  · exact n8005_0_0j7
  · exact n8005_0_0j8
  · exact n8005_0_0j9
  · exact n8005_0_0j10
private theorem n8006_0_0j0 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8006_0_0v (by simp) n8006_0_0t0
private theorem n8006_0_0j1 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8006_0_0v (by simp) n8006_0_0t1
private theorem n8006_0_0j2 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8006_0_0v (by simp) n8006_0_0t2
private theorem n8006_0_0j3 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8006_0_0v (by simp) n8006_0_0t3
private theorem n8006_0_0j5 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8006_0_0v (by simp) n8006_0_0t5
private theorem n8006_0_0j6 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8006_0_0v (fun _ => activeSpan133) n8006_0_0t6
private theorem n8006_0_0j7 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8006_0_0v (by simp) n8006_0_0t7
private theorem n8006_0_0j8 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8006_0_0v (by simp) n8006_0_0t8
private theorem n8006_0_0j9 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8006_0_0v (by simp) n8006_0_0t9
private theorem n8006_0_0j4 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8006_valid endpointValue8007_valid endpointPass8006_4
private theorem n8006_0_0j10 : SpanFeatureComponent (atomOwner ⟨8006,by decide⟩) 133 (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) (⟨2180147,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8006_valid endpointValue8007_valid endpointPass8006_10
theorem atomReplay8006 : Numerics.SpanFeatureBounds (atomOwner ⟨8006,by decide⟩) (atomSpan ⟨8006,by decide⟩) (atomLeft ⟨8006,by decide⟩) (atomRight ⟨8006,by decide⟩) := by
  have hs : atomSpan ⟨8006,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8006,by decide⟩ = (⟨3767236093,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8006,by decide⟩ = (⟨2180147,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8006_0_0j0
  · exact n8006_0_0j1
  · exact n8006_0_0j2
  · exact n8006_0_0j3
  · exact n8006_0_0j4
  · exact n8006_0_0j5
  · exact n8006_0_0j6
  · exact n8006_0_0j7
  · exact n8006_0_0j8
  · exact n8006_0_0j9
  · exact n8006_0_0j10
private theorem n8007_0_0j0 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8007_0_0v (by simp) n8007_0_0t0
private theorem n8007_0_0j1 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8007_0_0v (by simp) n8007_0_0t1
private theorem n8007_0_0j2 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8007_0_0v (by simp) n8007_0_0t2
private theorem n8007_0_0j3 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8007_0_0v (by simp) n8007_0_0t3
private theorem n8007_0_0j5 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8007_0_0v (by simp) n8007_0_0t5
private theorem n8007_0_0j6 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8007_0_0v (fun _ => activeSpan133) n8007_0_0t6
private theorem n8007_0_0j7 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8007_0_0v (by simp) n8007_0_0t7
private theorem n8007_0_0j8 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8007_0_0v (by simp) n8007_0_0t8
private theorem n8007_0_0j9 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8007_0_0v (by simp) n8007_0_0t9
private theorem n8007_0_0j4 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8007_valid endpointValue8008_valid endpointPass8007_4
private theorem n8007_0_0j10 : SpanFeatureComponent (atomOwner ⟨8007,by decide⟩) 133 (⟨2180147,3276800,by decide,by decide⟩ : ℚ) (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8007_valid endpointValue8008_valid endpointPass8007_10
theorem atomReplay8007 : Numerics.SpanFeatureBounds (atomOwner ⟨8007,by decide⟩) (atomSpan ⟨8007,by decide⟩) (atomLeft ⟨8007,by decide⟩) (atomRight ⟨8007,by decide⟩) := by
  have hs : atomSpan ⟨8007,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8007,by decide⟩ = (⟨2180147,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8007,by decide⟩ = (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8007_0_0j0
  · exact n8007_0_0j1
  · exact n8007_0_0j2
  · exact n8007_0_0j3
  · exact n8007_0_0j4
  · exact n8007_0_0j5
  · exact n8007_0_0j6
  · exact n8007_0_0j7
  · exact n8007_0_0j8
  · exact n8007_0_0j9
  · exact n8007_0_0j10
private theorem n8008_0_0j0 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8008_0_0v (by simp) n8008_0_0t0
private theorem n8008_0_0j1 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8008_0_0v (by simp) n8008_0_0t1
private theorem n8008_0_0j2 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8008_0_0v (by simp) n8008_0_0t2
private theorem n8008_0_0j3 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8008_0_0v (by simp) n8008_0_0t3
private theorem n8008_0_0j5 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8008_0_0v (by simp) n8008_0_0t5
private theorem n8008_0_0j6 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8008_0_0v (fun _ => activeSpan133) n8008_0_0t6
private theorem n8008_0_0j7 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8008_0_0v (by simp) n8008_0_0t7
private theorem n8008_0_0j8 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8008_0_0v (by simp) n8008_0_0t8
private theorem n8008_0_0j9 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8008_0_0v (by simp) n8008_0_0t9
private theorem n8008_0_0j4 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8008_valid endpointValue8009_valid endpointPass8008_4
private theorem n8008_0_0j10 : SpanFeatureComponent (atomOwner ⟨8008,by decide⟩) 133 (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) (⟨470926529,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8008_valid endpointValue8009_valid endpointPass8008_10
theorem atomReplay8008 : Numerics.SpanFeatureBounds (atomOwner ⟨8008,by decide⟩) (atomSpan ⟨8008,by decide⟩) (atomLeft ⟨8008,by decide⟩) (atomRight ⟨8008,by decide⟩) := by
  have hs : atomSpan ⟨8008,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8008,by decide⟩ = (⟨3767352731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8008,by decide⟩ = (⟨470926529,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8008_0_0j0
  · exact n8008_0_0j1
  · exact n8008_0_0j2
  · exact n8008_0_0j3
  · exact n8008_0_0j4
  · exact n8008_0_0j5
  · exact n8008_0_0j6
  · exact n8008_0_0j7
  · exact n8008_0_0j8
  · exact n8008_0_0j9
  · exact n8008_0_0j10
private theorem n8009_0_0j0 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8009_0_0v (by simp) n8009_0_0t0
private theorem n8009_0_0j1 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8009_0_0v (by simp) n8009_0_0t1
private theorem n8009_0_0j2 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8009_0_0v (by simp) n8009_0_0t2
private theorem n8009_0_0j3 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8009_0_0v (by simp) n8009_0_0t3
private theorem n8009_0_0j5 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8009_0_0v (by simp) n8009_0_0t5
private theorem n8009_0_0j6 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8009_0_0v (fun _ => activeSpan133) n8009_0_0t6
private theorem n8009_0_0j7 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8009_0_0v (by simp) n8009_0_0t7
private theorem n8009_0_0j8 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8009_0_0v (by simp) n8009_0_0t8
private theorem n8009_0_0j9 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8009_0_0v (by simp) n8009_0_0t9
private theorem n8009_0_0j4 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8009_valid endpointValue8010_valid endpointPass8009_4
private theorem n8009_0_0j10 : SpanFeatureComponent (atomOwner ⟨8009,by decide⟩) 133 (⟨470926529,707788800,by decide,by decide⟩ : ℚ) (⟨139536019,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8009_valid endpointValue8010_valid endpointPass8009_10
theorem atomReplay8009 : Numerics.SpanFeatureBounds (atomOwner ⟨8009,by decide⟩) (atomSpan ⟨8009,by decide⟩) (atomLeft ⟨8009,by decide⟩) (atomRight ⟨8009,by decide⟩) := by
  have hs : atomSpan ⟨8009,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8009,by decide⟩ = (⟨470926529,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8009,by decide⟩ = (⟨139536019,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8009_0_0j0
  · exact n8009_0_0j1
  · exact n8009_0_0j2
  · exact n8009_0_0j3
  · exact n8009_0_0j4
  · exact n8009_0_0j5
  · exact n8009_0_0j6
  · exact n8009_0_0j7
  · exact n8009_0_0j8
  · exact n8009_0_0j9
  · exact n8009_0_0j10
private theorem n8010_0_0j0 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8010_0_0v (by simp) n8010_0_0t0
private theorem n8010_0_0j1 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8010_0_0v (by simp) n8010_0_0t1
private theorem n8010_0_0j2 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8010_0_0v (by simp) n8010_0_0t2
private theorem n8010_0_0j3 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8010_0_0v (by simp) n8010_0_0t3
private theorem n8010_0_0j5 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8010_0_0v (by simp) n8010_0_0t5
private theorem n8010_0_0j6 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8010_0_0v (fun _ => activeSpan133) n8010_0_0t6
private theorem n8010_0_0j7 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8010_0_0v (by simp) n8010_0_0t7
private theorem n8010_0_0j8 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8010_0_0v (by simp) n8010_0_0t8
private theorem n8010_0_0j9 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8010_0_0v (by simp) n8010_0_0t9
private theorem n8010_0_0j4 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8010_valid endpointValue8011_valid endpointPass8010_4
private theorem n8010_0_0j10 : SpanFeatureComponent (atomOwner ⟨8010,by decide⟩) 133 (⟨139536019,209715200,by decide,by decide⟩ : ℚ) (⟨3593,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8010_valid endpointValue8011_valid endpointPass8010_10
theorem atomReplay8010 : Numerics.SpanFeatureBounds (atomOwner ⟨8010,by decide⟩) (atomSpan ⟨8010,by decide⟩) (atomLeft ⟨8010,by decide⟩) (atomRight ⟨8010,by decide⟩) := by
  have hs : atomSpan ⟨8010,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8010,by decide⟩ = (⟨139536019,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8010,by decide⟩ = (⟨3593,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8010_0_0j0
  · exact n8010_0_0j1
  · exact n8010_0_0j2
  · exact n8010_0_0j3
  · exact n8010_0_0j4
  · exact n8010_0_0j5
  · exact n8010_0_0j6
  · exact n8010_0_0j7
  · exact n8010_0_0j8
  · exact n8010_0_0j9
  · exact n8010_0_0j10
private theorem n8011_0_0j0 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8011_0_0v (by simp) n8011_0_0t0
private theorem n8011_0_0j1 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8011_0_0v (by simp) n8011_0_0t1
private theorem n8011_0_0j2 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8011_0_0v (by simp) n8011_0_0t2
private theorem n8011_0_0j3 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8011_0_0v (by simp) n8011_0_0t3
private theorem n8011_0_0j5 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8011_0_0v (by simp) n8011_0_0t5
private theorem n8011_0_0j6 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8011_0_0v (fun _ => activeSpan133) n8011_0_0t6
private theorem n8011_0_0j7 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8011_0_0v (by simp) n8011_0_0t7
private theorem n8011_0_0j8 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8011_0_0v (by simp) n8011_0_0t8
private theorem n8011_0_0j9 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8011_0_0v (by simp) n8011_0_0t9
private theorem n8011_0_0j4 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8011_valid endpointValue8012_valid endpointPass8011_4
private theorem n8011_0_0j10 : SpanFeatureComponent (atomOwner ⟨8011,by decide⟩) 133 (⟨3593,5400,by decide,by decide⟩ : ℚ) (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8011_valid endpointValue8012_valid endpointPass8011_10
theorem atomReplay8011 : Numerics.SpanFeatureBounds (atomOwner ⟨8011,by decide⟩) (atomSpan ⟨8011,by decide⟩) (atomLeft ⟨8011,by decide⟩) (atomRight ⟨8011,by decide⟩) := by
  have hs : atomSpan ⟨8011,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8011,by decide⟩ = (⟨3593,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8011,by decide⟩ = (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8011_0_0j0
  · exact n8011_0_0j1
  · exact n8011_0_0j2
  · exact n8011_0_0j3
  · exact n8011_0_0j4
  · exact n8011_0_0j5
  · exact n8011_0_0j6
  · exact n8011_0_0j7
  · exact n8011_0_0j8
  · exact n8011_0_0j9
  · exact n8011_0_0j10
private theorem n8012_0_0j0 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8012_0_0v (by simp) n8012_0_0t0
private theorem n8012_0_0j1 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8012_0_0v (by simp) n8012_0_0t1
private theorem n8012_0_0j2 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8012_0_0v (by simp) n8012_0_0t2
private theorem n8012_0_0j3 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8012_0_0v (by simp) n8012_0_0t3
private theorem n8012_0_0j5 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8012_0_0v (by simp) n8012_0_0t5
private theorem n8012_0_0j6 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8012_0_0v (fun _ => activeSpan133) n8012_0_0t6
private theorem n8012_0_0j7 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8012_0_0v (by simp) n8012_0_0t7
private theorem n8012_0_0j8 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8012_0_0v (by simp) n8012_0_0t8
private theorem n8012_0_0j9 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8012_0_0v (by simp) n8012_0_0t9
private theorem n8012_0_0j4 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8012_valid endpointValue8013_valid endpointPass8012_4
private theorem n8012_0_0j10 : SpanFeatureComponent (atomOwner ⟨8012,by decide⟩) 133 (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) (⟨17442861,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8012_valid endpointValue8013_valid endpointPass8012_10
theorem atomReplay8012 : Numerics.SpanFeatureBounds (atomOwner ⟨8012,by decide⟩) (atomSpan ⟨8012,by decide⟩) (atomLeft ⟨8012,by decide⟩) (atomRight ⟨8012,by decide⟩) := by
  have hs : atomSpan ⟨8012,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8012,by decide⟩ = (⟨3767595391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8012,by decide⟩ = (⟨17442861,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8012_0_0j0
  · exact n8012_0_0j1
  · exact n8012_0_0j2
  · exact n8012_0_0j3
  · exact n8012_0_0j4
  · exact n8012_0_0j5
  · exact n8012_0_0j6
  · exact n8012_0_0j7
  · exact n8012_0_0j8
  · exact n8012_0_0j9
  · exact n8012_0_0j10
private theorem n8013_0_0j0 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8013_0_0v (by simp) n8013_0_0t0
private theorem n8013_0_0j1 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8013_0_0v (by simp) n8013_0_0t1
private theorem n8013_0_0j2 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8013_0_0v (by simp) n8013_0_0t2
private theorem n8013_0_0j3 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8013_0_0v (by simp) n8013_0_0t3
private theorem n8013_0_0j5 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8013_0_0v (by simp) n8013_0_0t5
private theorem n8013_0_0j6 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8013_0_0v (fun _ => activeSpan133) n8013_0_0t6
private theorem n8013_0_0j7 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8013_0_0v (by simp) n8013_0_0t7
private theorem n8013_0_0j8 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8013_0_0v (by simp) n8013_0_0t8
private theorem n8013_0_0j9 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8013_0_0v (by simp) n8013_0_0t9
private theorem n8013_0_0j4 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8013_valid endpointValue8014_valid endpointPass8013_4
private theorem n8013_0_0j10 : SpanFeatureComponent (atomOwner ⟨8013,by decide⟩) 133 (⟨17442861,26214400,by decide,by decide⟩ : ℚ) (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8013_valid endpointValue8014_valid endpointPass8013_10
theorem atomReplay8013 : Numerics.SpanFeatureBounds (atomOwner ⟨8013,by decide⟩) (atomSpan ⟨8013,by decide⟩) (atomLeft ⟨8013,by decide⟩) (atomRight ⟨8013,by decide⟩) := by
  have hs : atomSpan ⟨8013,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8013,by decide⟩ = (⟨17442861,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8013,by decide⟩ = (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8013_0_0j0
  · exact n8013_0_0j1
  · exact n8013_0_0j2
  · exact n8013_0_0j3
  · exact n8013_0_0j4
  · exact n8013_0_0j5
  · exact n8013_0_0j6
  · exact n8013_0_0j7
  · exact n8013_0_0j8
  · exact n8013_0_0j9
  · exact n8013_0_0j10
private theorem n8014_0_0j0 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8014_0_0v (by simp) n8014_0_0t0
private theorem n8014_0_0j1 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8014_0_0v (by simp) n8014_0_0t1
private theorem n8014_0_0j2 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8014_0_0v (by simp) n8014_0_0t2
private theorem n8014_0_0j3 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8014_0_0v (by simp) n8014_0_0t3
private theorem n8014_0_0j5 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8014_0_0v (by simp) n8014_0_0t5
private theorem n8014_0_0j6 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8014_0_0v (fun _ => activeSpan133) n8014_0_0t6
private theorem n8014_0_0j7 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8014_0_0v (by simp) n8014_0_0t7
private theorem n8014_0_0j8 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8014_0_0v (by simp) n8014_0_0t8
private theorem n8014_0_0j9 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8014_0_0v (by simp) n8014_0_0t9
private theorem n8014_0_0j4 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8014_valid endpointValue8015_valid endpointPass8014_4
private theorem n8014_0_0j10 : SpanFeatureComponent (atomOwner ⟨8014,by decide⟩) 133 (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) (⟨58871647,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8014_valid endpointValue8015_valid endpointPass8014_10
theorem atomReplay8014 : Numerics.SpanFeatureBounds (atomOwner ⟨8014,by decide⟩) (atomSpan ⟨8014,by decide⟩) (atomLeft ⟨8014,by decide⟩) (atomRight ⟨8014,by decide⟩) := by
  have hs : atomSpan ⟨8014,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8014,by decide⟩ = (⟨3767721317,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8014,by decide⟩ = (⟨58871647,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8014_0_0j0
  · exact n8014_0_0j1
  · exact n8014_0_0j2
  · exact n8014_0_0j3
  · exact n8014_0_0j4
  · exact n8014_0_0j5
  · exact n8014_0_0j6
  · exact n8014_0_0j7
  · exact n8014_0_0j8
  · exact n8014_0_0j9
  · exact n8014_0_0j10
private theorem n8015_0_0j0 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8015_0_0v (by simp) n8015_0_0t0
private theorem n8015_0_0j1 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8015_0_0v (by simp) n8015_0_0t1
private theorem n8015_0_0j2 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8015_0_0v (by simp) n8015_0_0t2
private theorem n8015_0_0j3 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8015_0_0v (by simp) n8015_0_0t3
private theorem n8015_0_0j5 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8015_0_0v (by simp) n8015_0_0t5
private theorem n8015_0_0j6 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8015_0_0v (fun _ => activeSpan133) n8015_0_0t6
private theorem n8015_0_0j7 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8015_0_0v (by simp) n8015_0_0t7
private theorem n8015_0_0j8 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8015_0_0v (by simp) n8015_0_0t8
private theorem n8015_0_0j9 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8015_0_0v (by simp) n8015_0_0t9
private theorem n8015_0_0j4 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8015_valid endpointValue8016_valid endpointPass8015_4
private theorem n8015_0_0j10 : SpanFeatureComponent (atomOwner ⟨8015,by decide⟩) 133 (⟨58871647,88473600,by decide,by decide⟩ : ℚ) (⟨139550009,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8015_valid endpointValue8016_valid endpointPass8015_10
theorem atomReplay8015 : Numerics.SpanFeatureBounds (atomOwner ⟨8015,by decide⟩) (atomSpan ⟨8015,by decide⟩) (atomLeft ⟨8015,by decide⟩) (atomRight ⟨8015,by decide⟩) := by
  have hs : atomSpan ⟨8015,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8015,by decide⟩ = (⟨58871647,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8015,by decide⟩ = (⟨139550009,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8015_0_0j0
  · exact n8015_0_0j1
  · exact n8015_0_0j2
  · exact n8015_0_0j3
  · exact n8015_0_0j4
  · exact n8015_0_0j5
  · exact n8015_0_0j6
  · exact n8015_0_0j7
  · exact n8015_0_0j8
  · exact n8015_0_0j9
  · exact n8015_0_0j10
private theorem n8016_0_0j0 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8016_0_0v (by simp) n8016_0_0t0
private theorem n8016_0_0j1 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8016_0_0v (by simp) n8016_0_0t1
private theorem n8016_0_0j2 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8016_0_0v (by simp) n8016_0_0t2
private theorem n8016_0_0j3 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8016_0_0v (by simp) n8016_0_0t3
private theorem n8016_0_0j5 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8016_0_0v (by simp) n8016_0_0t5
private theorem n8016_0_0j6 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8016_0_0v (fun _ => activeSpan133) n8016_0_0t6
private theorem n8016_0_0j7 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8016_0_0v (by simp) n8016_0_0t7
private theorem n8016_0_0j8 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8016_0_0v (by simp) n8016_0_0t8
private theorem n8016_0_0j9 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8016_0_0v (by simp) n8016_0_0t9
private theorem n8016_0_0j4 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8016_valid endpointValue8017_valid endpointPass8016_4
private theorem n8016_0_0j10 : SpanFeatureComponent (atomOwner ⟨8016,by decide⟩) 133 (⟨139550009,209715200,by decide,by decide⟩ : ℚ) (⟨470989477,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8016_valid endpointValue8017_valid endpointPass8016_10
theorem atomReplay8016 : Numerics.SpanFeatureBounds (atomOwner ⟨8016,by decide⟩) (atomSpan ⟨8016,by decide⟩) (atomLeft ⟨8016,by decide⟩) (atomRight ⟨8016,by decide⟩) := by
  have hs : atomSpan ⟨8016,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8016,by decide⟩ = (⟨139550009,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8016,by decide⟩ = (⟨470989477,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8016_0_0j0
  · exact n8016_0_0j1
  · exact n8016_0_0j2
  · exact n8016_0_0j3
  · exact n8016_0_0j4
  · exact n8016_0_0j5
  · exact n8016_0_0j6
  · exact n8016_0_0j7
  · exact n8016_0_0j8
  · exact n8016_0_0j9
  · exact n8016_0_0j10
private theorem n8017_0_0j0 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8017_0_0v (by simp) n8017_0_0t0
private theorem n8017_0_0j1 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8017_0_0v (by simp) n8017_0_0t1
private theorem n8017_0_0j2 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8017_0_0v (by simp) n8017_0_0t2
private theorem n8017_0_0j3 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8017_0_0v (by simp) n8017_0_0t3
private theorem n8017_0_0j5 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8017_0_0v (by simp) n8017_0_0t5
private theorem n8017_0_0j6 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8017_0_0v (fun _ => activeSpan133) n8017_0_0t6
private theorem n8017_0_0j7 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8017_0_0v (by simp) n8017_0_0t7
private theorem n8017_0_0j8 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8017_0_0v (by simp) n8017_0_0t8
private theorem n8017_0_0j9 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8017_0_0v (by simp) n8017_0_0t9
private theorem n8017_0_0j4 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8017_valid endpointValue8018_valid endpointPass8017_4
private theorem n8017_0_0j10 : SpanFeatureComponent (atomOwner ⟨8017,by decide⟩) 133 (⟨470989477,707788800,by decide,by decide⟩ : ℚ) (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8017_valid endpointValue8018_valid endpointPass8017_10
theorem atomReplay8017 : Numerics.SpanFeatureBounds (atomOwner ⟨8017,by decide⟩) (atomSpan ⟨8017,by decide⟩) (atomLeft ⟨8017,by decide⟩) (atomRight ⟨8017,by decide⟩) := by
  have hs : atomSpan ⟨8017,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8017,by decide⟩ = (⟨470989477,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8017,by decide⟩ = (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8017_0_0j0
  · exact n8017_0_0j1
  · exact n8017_0_0j2
  · exact n8017_0_0j3
  · exact n8017_0_0j4
  · exact n8017_0_0j5
  · exact n8017_0_0j6
  · exact n8017_0_0j7
  · exact n8017_0_0j8
  · exact n8017_0_0j9
  · exact n8017_0_0j10
private theorem n8018_0_0j0 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8018_0_0v (by simp) n8018_0_0t0
private theorem n8018_0_0j1 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8018_0_0v (by simp) n8018_0_0t1
private theorem n8018_0_0j2 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8018_0_0v (by simp) n8018_0_0t2
private theorem n8018_0_0j3 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8018_0_0v (by simp) n8018_0_0t3
private theorem n8018_0_0j5 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8018_0_0v (by simp) n8018_0_0t5
private theorem n8018_0_0j6 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8018_0_0v (fun _ => activeSpan133) n8018_0_0t6
private theorem n8018_0_0j7 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8018_0_0v (by simp) n8018_0_0t7
private theorem n8018_0_0j8 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8018_0_0v (by simp) n8018_0_0t8
private theorem n8018_0_0j9 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8018_0_0v (by simp) n8018_0_0t9
private theorem n8018_0_0j4 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8018_valid endpointValue8019_valid endpointPass8018_4
private theorem n8018_0_0j10 : SpanFeatureComponent (atomOwner ⟨8018,by decide⟩) 133 (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) (⟨272573,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8018_valid endpointValue8019_valid endpointPass8018_10
theorem atomReplay8018 : Numerics.SpanFeatureBounds (atomOwner ⟨8018,by decide⟩) (atomSpan ⟨8018,by decide⟩) (atomLeft ⟨8018,by decide⟩) (atomRight ⟨8018,by decide⟩) := by
  have hs : atomSpan ⟨8018,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8018,by decide⟩ = (⟨3767982121,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8018,by decide⟩ = (⟨272573,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8018_0_0j0
  · exact n8018_0_0j1
  · exact n8018_0_0j2
  · exact n8018_0_0j3
  · exact n8018_0_0j4
  · exact n8018_0_0j5
  · exact n8018_0_0j6
  · exact n8018_0_0j7
  · exact n8018_0_0j8
  · exact n8018_0_0j9
  · exact n8018_0_0j10
private theorem n8019_0_0j0 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8019_0_0v (by simp) n8019_0_0t0
private theorem n8019_0_0j1 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8019_0_0v (by simp) n8019_0_0t1
private theorem n8019_0_0j2 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8019_0_0v (by simp) n8019_0_0t2
private theorem n8019_0_0j3 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8019_0_0v (by simp) n8019_0_0t3
private theorem n8019_0_0j5 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8019_0_0v (by simp) n8019_0_0t5
private theorem n8019_0_0j6 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8019_0_0v (fun _ => activeSpan133) n8019_0_0t6
private theorem n8019_0_0j7 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8019_0_0v (by simp) n8019_0_0t7
private theorem n8019_0_0j8 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8019_0_0v (by simp) n8019_0_0t8
private theorem n8019_0_0j9 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8019_0_0v (by simp) n8019_0_0t9
private theorem n8019_0_0j4 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8019_valid endpointValue8020_valid endpointPass8019_4
private theorem n8019_0_0j10 : SpanFeatureComponent (atomOwner ⟨8019,by decide⟩) 133 (⟨272573,409600,by decide,by decide⟩ : ℚ) (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8019_valid endpointValue8020_valid endpointPass8019_10
theorem atomReplay8019 : Numerics.SpanFeatureBounds (atomOwner ⟨8019,by decide⟩) (atomSpan ⟨8019,by decide⟩) (atomLeft ⟨8019,by decide⟩) (atomRight ⟨8019,by decide⟩) := by
  have hs : atomSpan ⟨8019,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8019,by decide⟩ = (⟨272573,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8019,by decide⟩ = (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8019_0_0j0
  · exact n8019_0_0j1
  · exact n8019_0_0j2
  · exact n8019_0_0j3
  · exact n8019_0_0j4
  · exact n8019_0_0j5
  · exact n8019_0_0j6
  · exact n8019_0_0j7
  · exact n8019_0_0j8
  · exact n8019_0_0j9
  · exact n8019_0_0j10
private theorem n8020_0_0j0 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8020_0_0v (by simp) n8020_0_0t0
private theorem n8020_0_0j1 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8020_0_0v (by simp) n8020_0_0t1
private theorem n8020_0_0j2 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8020_0_0v (by simp) n8020_0_0t2
private theorem n8020_0_0j3 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8020_0_0v (by simp) n8020_0_0t3
private theorem n8020_0_0j5 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8020_0_0v (by simp) n8020_0_0t5
private theorem n8020_0_0j6 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8020_0_0v (fun _ => activeSpan133) n8020_0_0t6
private theorem n8020_0_0j7 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8020_0_0v (by simp) n8020_0_0t7
private theorem n8020_0_0j8 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8020_0_0v (by simp) n8020_0_0t8
private theorem n8020_0_0j9 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8020_0_0v (by simp) n8020_0_0t9
private theorem n8020_0_0j4 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8020_valid endpointValue8021_valid endpointPass8020_4
private theorem n8020_0_0j10 : SpanFeatureComponent (atomOwner ⟨8020,by decide⟩) 133 (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) (⟨471023171,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8020_valid endpointValue8021_valid endpointPass8020_10
theorem atomReplay8020 : Numerics.SpanFeatureBounds (atomOwner ⟨8020,by decide⟩) (atomSpan ⟨8020,by decide⟩) (atomLeft ⟨8020,by decide⟩) (atomRight ⟨8020,by decide⟩) := by
  have hs : atomSpan ⟨8020,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8020,by decide⟩ = (⟨3768116903,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8020,by decide⟩ = (⟨471023171,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8020_0_0j0
  · exact n8020_0_0j1
  · exact n8020_0_0j2
  · exact n8020_0_0j3
  · exact n8020_0_0j4
  · exact n8020_0_0j5
  · exact n8020_0_0j6
  · exact n8020_0_0j7
  · exact n8020_0_0j8
  · exact n8020_0_0j9
  · exact n8020_0_0j10
private theorem n8021_0_0j0 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8021_0_0v (by simp) n8021_0_0t0
private theorem n8021_0_0j1 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8021_0_0v (by simp) n8021_0_0t1
private theorem n8021_0_0j2 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8021_0_0v (by simp) n8021_0_0t2
private theorem n8021_0_0j3 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8021_0_0v (by simp) n8021_0_0t3
private theorem n8021_0_0j5 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8021_0_0v (by simp) n8021_0_0t5
private theorem n8021_0_0j6 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8021_0_0v (fun _ => activeSpan133) n8021_0_0t6
private theorem n8021_0_0j7 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8021_0_0v (by simp) n8021_0_0t7
private theorem n8021_0_0j8 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8021_0_0v (by simp) n8021_0_0t8
private theorem n8021_0_0j9 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8021_0_0v (by simp) n8021_0_0t9
private theorem n8021_0_0j4 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8021_valid endpointValue8022_valid endpointPass8021_4
private theorem n8021_0_0j10 : SpanFeatureComponent (atomOwner ⟨8021,by decide⟩) 133 (⟨471023171,707788800,by decide,by decide⟩ : ℚ) (⟨139564983,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8021_valid endpointValue8022_valid endpointPass8021_10
theorem atomReplay8021 : Numerics.SpanFeatureBounds (atomOwner ⟨8021,by decide⟩) (atomSpan ⟨8021,by decide⟩) (atomLeft ⟨8021,by decide⟩) (atomRight ⟨8021,by decide⟩) := by
  have hs : atomSpan ⟨8021,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8021,by decide⟩ = (⟨471023171,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8021,by decide⟩ = (⟨139564983,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8021_0_0j0
  · exact n8021_0_0j1
  · exact n8021_0_0j2
  · exact n8021_0_0j3
  · exact n8021_0_0j4
  · exact n8021_0_0j5
  · exact n8021_0_0j6
  · exact n8021_0_0j7
  · exact n8021_0_0j8
  · exact n8021_0_0j9
  · exact n8021_0_0j10
private theorem n8022_0_0j0 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8022_0_0v (by simp) n8022_0_0t0
private theorem n8022_0_0j1 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8022_0_0v (by simp) n8022_0_0t1
private theorem n8022_0_0j2 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8022_0_0v (by simp) n8022_0_0t2
private theorem n8022_0_0j3 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8022_0_0v (by simp) n8022_0_0t3
private theorem n8022_0_0j5 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8022_0_0v (by simp) n8022_0_0t5
private theorem n8022_0_0j6 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8022_0_0v (fun _ => activeSpan133) n8022_0_0t6
private theorem n8022_0_0j7 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8022_0_0v (by simp) n8022_0_0t7
private theorem n8022_0_0j8 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8022_0_0v (by simp) n8022_0_0t8
private theorem n8022_0_0j9 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8022_0_0v (by simp) n8022_0_0t9
private theorem n8022_0_0j4 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8022_valid endpointValue8023_valid endpointPass8022_4
private theorem n8022_0_0j10 : SpanFeatureComponent (atomOwner ⟨8022,by decide⟩) 133 (⟨139564983,209715200,by decide,by decide⟩ : ℚ) (⟨58880069,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8022_valid endpointValue8023_valid endpointPass8022_10
theorem atomReplay8022 : Numerics.SpanFeatureBounds (atomOwner ⟨8022,by decide⟩) (atomSpan ⟨8022,by decide⟩) (atomLeft ⟨8022,by decide⟩) (atomRight ⟨8022,by decide⟩) := by
  have hs : atomSpan ⟨8022,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8022,by decide⟩ = (⟨139564983,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8022,by decide⟩ = (⟨58880069,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8022_0_0j0
  · exact n8022_0_0j1
  · exact n8022_0_0j2
  · exact n8022_0_0j3
  · exact n8022_0_0j4
  · exact n8022_0_0j5
  · exact n8022_0_0j6
  · exact n8022_0_0j7
  · exact n8022_0_0j8
  · exact n8022_0_0j9
  · exact n8022_0_0j10
private theorem n8023_0_0j0 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8023_0_0v (by simp) n8023_0_0t0
private theorem n8023_0_0j1 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8023_0_0v (by simp) n8023_0_0t1
private theorem n8023_0_0j2 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8023_0_0v (by simp) n8023_0_0t2
private theorem n8023_0_0j3 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8023_0_0v (by simp) n8023_0_0t3
private theorem n8023_0_0j5 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8023_0_0v (by simp) n8023_0_0t5
private theorem n8023_0_0j6 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8023_0_0v (fun _ => activeSpan133) n8023_0_0t6
private theorem n8023_0_0j7 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8023_0_0v (by simp) n8023_0_0t7
private theorem n8023_0_0j8 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8023_0_0v (by simp) n8023_0_0t8
private theorem n8023_0_0j9 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8023_0_0v (by simp) n8023_0_0t9
private theorem n8023_0_0j4 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8023_valid endpointValue8024_valid endpointPass8023_4
private theorem n8023_0_0j10 : SpanFeatureComponent (atomOwner ⟨8023,by decide⟩) 133 (⟨58880069,88473600,by decide,by decide⟩ : ℚ) (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8023_valid endpointValue8024_valid endpointPass8023_10
theorem atomReplay8023 : Numerics.SpanFeatureBounds (atomOwner ⟨8023,by decide⟩) (atomSpan ⟨8023,by decide⟩) (atomLeft ⟨8023,by decide⟩) (atomRight ⟨8023,by decide⟩) := by
  have hs : atomSpan ⟨8023,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8023,by decide⟩ = (⟨58880069,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8023,by decide⟩ = (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8023_0_0j0
  · exact n8023_0_0j1
  · exact n8023_0_0j2
  · exact n8023_0_0j3
  · exact n8023_0_0j4
  · exact n8023_0_0j5
  · exact n8023_0_0j6
  · exact n8023_0_0j7
  · exact n8023_0_0j8
  · exact n8023_0_0j9
  · exact n8023_0_0j10
private theorem n8024_0_0j0 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8024_0_0v (by simp) n8024_0_0t0
private theorem n8024_0_0j1 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8024_0_0v (by simp) n8024_0_0t1
private theorem n8024_0_0j2 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8024_0_0v (by simp) n8024_0_0t2
private theorem n8024_0_0j3 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8024_0_0v (by simp) n8024_0_0t3
private theorem n8024_0_0j5 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8024_0_0v (by simp) n8024_0_0t5
private theorem n8024_0_0j6 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8024_0_0v (fun _ => activeSpan133) n8024_0_0t6
private theorem n8024_0_0j7 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8024_0_0v (by simp) n8024_0_0t7
private theorem n8024_0_0j8 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8024_0_0v (by simp) n8024_0_0t8
private theorem n8024_0_0j9 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8024_0_0v (by simp) n8024_0_0t9
private theorem n8024_0_0j4 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8024_valid endpointValue8025_valid endpointPass8024_4
private theorem n8024_0_0j10 : SpanFeatureComponent (atomOwner ⟨8024,by decide⟩) 133 (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) (⟨17446603,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8024_valid endpointValue8025_valid endpointPass8024_10
theorem atomReplay8024 : Numerics.SpanFeatureBounds (atomOwner ⟨8024,by decide⟩) (atomSpan ⟨8024,by decide⟩) (atomLeft ⟨8024,by decide⟩) (atomRight ⟨8024,by decide⟩) := by
  have hs : atomSpan ⟨8024,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8024,by decide⟩ = (⟨3768394987,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8024,by decide⟩ = (⟨17446603,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8024_0_0j0
  · exact n8024_0_0j1
  · exact n8024_0_0j2
  · exact n8024_0_0j3
  · exact n8024_0_0j4
  · exact n8024_0_0j5
  · exact n8024_0_0j6
  · exact n8024_0_0j7
  · exact n8024_0_0j8
  · exact n8024_0_0j9
  · exact n8024_0_0j10
private theorem n8025_0_0j0 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8025_0_0v (by simp) n8025_0_0t0
private theorem n8025_0_0j1 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8025_0_0v (by simp) n8025_0_0t1
private theorem n8025_0_0j2 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8025_0_0v (by simp) n8025_0_0t2
private theorem n8025_0_0j3 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8025_0_0v (by simp) n8025_0_0t3
private theorem n8025_0_0j5 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8025_0_0v (by simp) n8025_0_0t5
private theorem n8025_0_0j6 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8025_0_0v (fun _ => activeSpan133) n8025_0_0t6
private theorem n8025_0_0j7 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8025_0_0v (by simp) n8025_0_0t7
private theorem n8025_0_0j8 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8025_0_0v (by simp) n8025_0_0t8
private theorem n8025_0_0j9 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8025_0_0v (by simp) n8025_0_0t9
private theorem n8025_0_0j4 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8025_valid endpointValue8026_valid endpointPass8025_4
private theorem n8025_0_0j10 : SpanFeatureComponent (atomOwner ⟨8025,by decide⟩) 133 (⟨17446603,26214400,by decide,by decide⟩ : ℚ) (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8025_valid endpointValue8026_valid endpointPass8025_10
theorem atomReplay8025 : Numerics.SpanFeatureBounds (atomOwner ⟨8025,by decide⟩) (atomSpan ⟨8025,by decide⟩) (atomLeft ⟨8025,by decide⟩) (atomRight ⟨8025,by decide⟩) := by
  have hs : atomSpan ⟨8025,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8025,by decide⟩ = (⟨17446603,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8025,by decide⟩ = (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8025_0_0j0
  · exact n8025_0_0j1
  · exact n8025_0_0j2
  · exact n8025_0_0j3
  · exact n8025_0_0j4
  · exact n8025_0_0j5
  · exact n8025_0_0j6
  · exact n8025_0_0j7
  · exact n8025_0_0j8
  · exact n8025_0_0j9
  · exact n8025_0_0j10
private theorem n8026_0_0j0 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8026_0_0v (by simp) n8026_0_0t0
private theorem n8026_0_0j1 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8026_0_0v (by simp) n8026_0_0t1
private theorem n8026_0_0j2 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8026_0_0v (by simp) n8026_0_0t2
private theorem n8026_0_0j3 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8026_0_0v (by simp) n8026_0_0t3
private theorem n8026_0_0j5 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8026_0_0v (by simp) n8026_0_0t5
private theorem n8026_0_0j6 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8026_0_0v (fun _ => activeSpan133) n8026_0_0t6
private theorem n8026_0_0j7 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8026_0_0v (by simp) n8026_0_0t7
private theorem n8026_0_0j8 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8026_0_0v (by simp) n8026_0_0t8
private theorem n8026_0_0j9 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8026_0_0v (by simp) n8026_0_0t9
private theorem n8026_0_0j4 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8026_valid endpointValue8027_valid endpointPass8026_4
private theorem n8026_0_0j10 : SpanFeatureComponent (atomOwner ⟨8026,by decide⟩) 133 (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) (⟨920071,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8026_valid endpointValue8027_valid endpointPass8026_10
theorem atomReplay8026 : Numerics.SpanFeatureBounds (atomOwner ⟨8026,by decide⟩) (atomSpan ⟨8026,by decide⟩) (atomLeft ⟨8026,by decide⟩) (atomRight ⟨8026,by decide⟩) := by
  have hs : atomSpan ⟨8026,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8026,by decide⟩ = (⟨3768538193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8026,by decide⟩ = (⟨920071,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8026_0_0j0
  · exact n8026_0_0j1
  · exact n8026_0_0j2
  · exact n8026_0_0j3
  · exact n8026_0_0j4
  · exact n8026_0_0j5
  · exact n8026_0_0j6
  · exact n8026_0_0j7
  · exact n8026_0_0j8
  · exact n8026_0_0j9
  · exact n8026_0_0j10
private theorem n8027_0_0j0 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8027_0_0v (by simp) n8027_0_0t0
private theorem n8027_0_0j1 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8027_0_0v (by simp) n8027_0_0t1
private theorem n8027_0_0j2 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8027_0_0v (by simp) n8027_0_0t2
private theorem n8027_0_0j3 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8027_0_0v (by simp) n8027_0_0t3
private theorem n8027_0_0j5 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8027_0_0v (by simp) n8027_0_0t5
private theorem n8027_0_0j6 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8027_0_0v (fun _ => activeSpan133) n8027_0_0t6
private theorem n8027_0_0j7 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8027_0_0v (by simp) n8027_0_0t7
private theorem n8027_0_0j8 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8027_0_0v (by simp) n8027_0_0t8
private theorem n8027_0_0j9 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8027_0_0v (by simp) n8027_0_0t9
private theorem n8027_0_0j4 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8027_valid endpointValue8028_valid endpointPass8027_4
private theorem n8027_0_0j10 : SpanFeatureComponent (atomOwner ⟨8027,by decide⟩) 133 (⟨920071,1382400,by decide,by decide⟩ : ℚ) (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8027_valid endpointValue8028_valid endpointPass8027_10
theorem atomReplay8027 : Numerics.SpanFeatureBounds (atomOwner ⟨8027,by decide⟩) (atomSpan ⟨8027,by decide⟩) (atomLeft ⟨8027,by decide⟩) (atomRight ⟨8027,by decide⟩) := by
  have hs : atomSpan ⟨8027,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8027,by decide⟩ = (⟨920071,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8027,by decide⟩ = (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8027_0_0j0
  · exact n8027_0_0j1
  · exact n8027_0_0j2
  · exact n8027_0_0j3
  · exact n8027_0_0j4
  · exact n8027_0_0j5
  · exact n8027_0_0j6
  · exact n8027_0_0j7
  · exact n8027_0_0j8
  · exact n8027_0_0j9
  · exact n8027_0_0j10
private theorem n8028_0_0j0 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8028_0_0v (by simp) n8028_0_0t0
private theorem n8028_0_0j1 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8028_0_0v (by simp) n8028_0_0t1
private theorem n8028_0_0j2 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8028_0_0v (by simp) n8028_0_0t2
private theorem n8028_0_0j3 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8028_0_0v (by simp) n8028_0_0t3
private theorem n8028_0_0j5 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8028_0_0v (by simp) n8028_0_0t5
private theorem n8028_0_0j6 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8028_0_0v (fun _ => activeSpan133) n8028_0_0t6
private theorem n8028_0_0j7 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8028_0_0v (by simp) n8028_0_0t7
private theorem n8028_0_0j8 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8028_0_0v (by simp) n8028_0_0t8
private theorem n8028_0_0j9 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8028_0_0v (by simp) n8028_0_0t9
private theorem n8028_0_0j4 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8028_valid endpointValue8029_valid endpointPass8028_4
private theorem n8028_0_0j10 : SpanFeatureComponent (atomOwner ⟨8028,by decide⟩) 133 (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) (⟨139580893,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8028_valid endpointValue8029_valid endpointPass8028_10
theorem atomReplay8028 : Numerics.SpanFeatureBounds (atomOwner ⟨8028,by decide⟩) (atomSpan ⟨8028,by decide⟩) (atomLeft ⟨8028,by decide⟩) (atomRight ⟨8028,by decide⟩) := by
  have hs : atomSpan ⟨8028,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8028,by decide⟩ = (⟨30149179039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8028,by decide⟩ = (⟨139580893,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8028_0_0j0
  · exact n8028_0_0j1
  · exact n8028_0_0j2
  · exact n8028_0_0j3
  · exact n8028_0_0j4
  · exact n8028_0_0j5
  · exact n8028_0_0j6
  · exact n8028_0_0j7
  · exact n8028_0_0j8
  · exact n8028_0_0j9
  · exact n8028_0_0j10
private theorem n8029_0_0j0 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8029_0_0v (by simp) n8029_0_0t0
private theorem n8029_0_0j1 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8029_0_0v (by simp) n8029_0_0t1
private theorem n8029_0_0j2 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8029_0_0v (by simp) n8029_0_0t2
private theorem n8029_0_0j3 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8029_0_0v (by simp) n8029_0_0t3
private theorem n8029_0_0j5 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8029_0_0v (by simp) n8029_0_0t5
private theorem n8029_0_0j6 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8029_0_0v (fun _ => activeSpan133) n8029_0_0t6
private theorem n8029_0_0j7 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8029_0_0v (by simp) n8029_0_0t7
private theorem n8029_0_0j8 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8029_0_0v (by simp) n8029_0_0t8
private theorem n8029_0_0j9 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8029_0_0v (by simp) n8029_0_0t9
private theorem n8029_0_0j4 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8029_valid endpointValue8030_valid endpointPass8029_4
private theorem n8029_0_0j10 : SpanFeatureComponent (atomOwner ⟨8029,by decide⟩) 133 (⟨139580893,209715200,by decide,by decide⟩ : ℚ) (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8029_valid endpointValue8030_valid endpointPass8029_10
theorem atomReplay8029 : Numerics.SpanFeatureBounds (atomOwner ⟨8029,by decide⟩) (atomSpan ⟨8029,by decide⟩) (atomLeft ⟨8029,by decide⟩) (atomRight ⟨8029,by decide⟩) := by
  have hs : atomSpan ⟨8029,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8029,by decide⟩ = (⟨139580893,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8029,by decide⟩ = (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8029_0_0j0
  · exact n8029_0_0j1
  · exact n8029_0_0j2
  · exact n8029_0_0j3
  · exact n8029_0_0j4
  · exact n8029_0_0j5
  · exact n8029_0_0j6
  · exact n8029_0_0j7
  · exact n8029_0_0j8
  · exact n8029_0_0j9
  · exact n8029_0_0j10
private theorem n8030_0_0j0 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8030_0_0v (by simp) n8030_0_0t0
private theorem n8030_0_0j1 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8030_0_0v (by simp) n8030_0_0t1
private theorem n8030_0_0j2 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8030_0_0v (by simp) n8030_0_0t2
private theorem n8030_0_0j3 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8030_0_0v (by simp) n8030_0_0t3
private theorem n8030_0_0j5 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8030_0_0v (by simp) n8030_0_0t5
private theorem n8030_0_0j6 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8030_0_0v (fun _ => activeSpan133) n8030_0_0t6
private theorem n8030_0_0j7 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8030_0_0v (by simp) n8030_0_0t7
private theorem n8030_0_0j8 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8030_0_0v (by simp) n8030_0_0t8
private theorem n8030_0_0j9 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8030_0_0v (by simp) n8030_0_0t9
private theorem n8030_0_0j4 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8030_valid endpointValue8031_valid endpointPass8030_4
private theorem n8030_0_0j10 : SpanFeatureComponent (atomOwner ⟨8030,by decide⟩) 133 (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) (⟨471094759,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8030_valid endpointValue8031_valid endpointPass8030_10
theorem atomReplay8030 : Numerics.SpanFeatureBounds (atomOwner ⟨8030,by decide⟩) (atomSpan ⟨8030,by decide⟩) (atomLeft ⟨8030,by decide⟩) (atomRight ⟨8030,by decide⟩) := by
  have hs : atomSpan ⟨8030,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8030,by decide⟩ = (⟨30149768069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8030,by decide⟩ = (⟨471094759,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8030_0_0j0
  · exact n8030_0_0j1
  · exact n8030_0_0j2
  · exact n8030_0_0j3
  · exact n8030_0_0j4
  · exact n8030_0_0j5
  · exact n8030_0_0j6
  · exact n8030_0_0j7
  · exact n8030_0_0j8
  · exact n8030_0_0j9
  · exact n8030_0_0j10
private theorem n8031_0_0j0 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8031_0_0v (by simp) n8031_0_0t0
private theorem n8031_0_0j1 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8031_0_0v (by simp) n8031_0_0t1
private theorem n8031_0_0j2 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8031_0_0v (by simp) n8031_0_0t2
private theorem n8031_0_0j3 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8031_0_0v (by simp) n8031_0_0t3
private theorem n8031_0_0j5 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8031_0_0v (by simp) n8031_0_0t5
private theorem n8031_0_0j6 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8031_0_0v (fun _ => activeSpan133) n8031_0_0t6
private theorem n8031_0_0j7 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8031_0_0v (by simp) n8031_0_0t7
private theorem n8031_0_0j8 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8031_0_0v (by simp) n8031_0_0t8
private theorem n8031_0_0j9 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8031_0_0v (by simp) n8031_0_0t9
private theorem n8031_0_0j4 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8031_valid endpointValue8032_valid endpointPass8031_4
private theorem n8031_0_0j10 : SpanFeatureComponent (atomOwner ⟨8031,by decide⟩) 133 (⟨471094759,707788800,by decide,by decide⟩ : ℚ) (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8031_valid endpointValue8032_valid endpointPass8031_10
theorem atomReplay8031 : Numerics.SpanFeatureBounds (atomOwner ⟨8031,by decide⟩) (atomSpan ⟨8031,by decide⟩) (atomLeft ⟨8031,by decide⟩) (atomRight ⟨8031,by decide⟩) := by
  have hs : atomSpan ⟨8031,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8031,by decide⟩ = (⟨471094759,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8031,by decide⟩ = (⟨1116680089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8031_0_0j0
  · exact n8031_0_0j1
  · exact n8031_0_0j2
  · exact n8031_0_0j3
  · exact n8031_0_0j4
  · exact n8031_0_0j5
  · exact n8031_0_0j6
  · exact n8031_0_0j7
  · exact n8031_0_0j8
  · exact n8031_0_0j9
  · exact n8031_0_0j10

theorem replayPart250 : CoversIndices AtomReplayed 8000 8032 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8000 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8000
  · intro h
    exact atomReplay8001
  · intro h
    exact atomReplay8002
  · intro h
    exact atomReplay8003
  · intro h
    exact atomReplay8004
  · intro h
    exact atomReplay8005
  · intro h
    exact atomReplay8006
  · intro h
    exact atomReplay8007
  · intro h
    exact atomReplay8008
  · intro h
    exact atomReplay8009
  · intro h
    exact atomReplay8010
  · intro h
    exact atomReplay8011
  · intro h
    exact atomReplay8012
  · intro h
    exact atomReplay8013
  · intro h
    exact atomReplay8014
  · intro h
    exact atomReplay8015
  · intro h
    exact atomReplay8016
  · intro h
    exact atomReplay8017
  · intro h
    exact atomReplay8018
  · intro h
    exact atomReplay8019
  · intro h
    exact atomReplay8020
  · intro h
    exact atomReplay8021
  · intro h
    exact atomReplay8022
  · intro h
    exact atomReplay8023
  · intro h
    exact atomReplay8024
  · intro h
    exact atomReplay8025
  · intro h
    exact atomReplay8026
  · intro h
    exact atomReplay8027
  · intro h
    exact atomReplay8028
  · intro h
    exact atomReplay8029
  · intro h
    exact atomReplay8030
  · intro h
    exact atomReplay8031
end Frankl.CertificateFeature
