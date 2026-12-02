import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part045
import Frankl.CertificateFeatureReplay.Part043
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1440_0_0j0 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1440_0_0v (by simp) n1440_0_0t0
private theorem n1440_0_0j1 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1440_0_0v (by simp) n1440_0_0t1
private theorem n1440_0_0j2 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1440_0_0v (by simp) n1440_0_0t2
private theorem n1440_0_0j3 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1440_0_0v (by simp) n1440_0_0t3
private theorem n1440_0_0j5 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1440_0_0v (by simp) n1440_0_0t5
private theorem n1440_0_0j6 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1440_0_0v (fun _ => activeSpan121) n1440_0_0t6
private theorem n1440_0_0j7 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1440_0_0v (by simp) n1440_0_0t7
private theorem n1440_0_0j8 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1440_0_0v (by simp) n1440_0_0t8
private theorem n1440_0_0j9 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1440_0_0v (by simp) n1440_0_0t9
private theorem n1440_0_0j4 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1440_valid endpointValue1441_valid endpointPass1440_4
private theorem n1440_0_0j10 : SpanFeatureComponent (atomOwner ⟨1440,by decide⟩) 121 (⟨3899,6400,by decide,by decide⟩ : ℚ) (⟨53904887,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1440_valid endpointValue1441_valid endpointPass1440_10
theorem atomReplay1440 : Numerics.SpanFeatureBounds (atomOwner ⟨1440,by decide⟩) (atomSpan ⟨1440,by decide⟩) (atomLeft ⟨1440,by decide⟩) (atomRight ⟨1440,by decide⟩) := by
  have hs : atomSpan ⟨1440,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1440,by decide⟩ = (⟨3899,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1440,by decide⟩ = (⟨53904887,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1440_0_0j0
  · exact n1440_0_0j1
  · exact n1440_0_0j2
  · exact n1440_0_0j3
  · exact n1440_0_0j4
  · exact n1440_0_0j5
  · exact n1440_0_0j6
  · exact n1440_0_0j7
  · exact n1440_0_0j8
  · exact n1440_0_0j9
  · exact n1440_0_0j10
private theorem n1441_0_0j0 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1441_0_0v (by simp) n1441_0_0t0
private theorem n1441_0_0j1 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1441_0_0v (by simp) n1441_0_0t1
private theorem n1441_0_0j2 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1441_0_0v (by simp) n1441_0_0t2
private theorem n1441_0_0j3 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1441_0_0v (by simp) n1441_0_0t3
private theorem n1441_0_0j5 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1441_0_0v (by simp) n1441_0_0t5
private theorem n1441_0_0j6 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1441_0_0v (fun _ => activeSpan121) n1441_0_0t6
private theorem n1441_0_0j7 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1441_0_0v (by simp) n1441_0_0t7
private theorem n1441_0_0j8 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1441_0_0v (by simp) n1441_0_0t8
private theorem n1441_0_0j9 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1441_0_0v (by simp) n1441_0_0t9
private theorem n1441_0_0j4 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1441_valid endpointValue1442_valid endpointPass1441_4
private theorem n1441_0_0j10 : SpanFeatureComponent (atomOwner ⟨1441,by decide⟩) 121 (⟨53904887,88473600,by decide,by decide⟩ : ℚ) (⟨6738731,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1441_valid endpointValue1442_valid endpointPass1441_10
theorem atomReplay1441 : Numerics.SpanFeatureBounds (atomOwner ⟨1441,by decide⟩) (atomSpan ⟨1441,by decide⟩) (atomLeft ⟨1441,by decide⟩) (atomRight ⟨1441,by decide⟩) := by
  have hs : atomSpan ⟨1441,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1441,by decide⟩ = (⟨53904887,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1441,by decide⟩ = (⟨6738731,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1441_0_0j0
  · exact n1441_0_0j1
  · exact n1441_0_0j2
  · exact n1441_0_0j3
  · exact n1441_0_0j4
  · exact n1441_0_0j5
  · exact n1441_0_0j6
  · exact n1441_0_0j7
  · exact n1441_0_0j8
  · exact n1441_0_0j9
  · exact n1441_0_0j10
private theorem n1442_0_0j0 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1442_0_0v (by simp) n1442_0_0t0
private theorem n1442_0_0j1 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1442_0_0v (by simp) n1442_0_0t1
private theorem n1442_0_0j2 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1442_0_0v (by simp) n1442_0_0t2
private theorem n1442_0_0j3 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1442_0_0v (by simp) n1442_0_0t3
private theorem n1442_0_0j5 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1442_0_0v (by simp) n1442_0_0t5
private theorem n1442_0_0j6 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1442_0_0v (fun _ => activeSpan121) n1442_0_0t6
private theorem n1442_0_0j7 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1442_0_0v (by simp) n1442_0_0t7
private theorem n1442_0_0j8 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1442_0_0v (by simp) n1442_0_0t8
private theorem n1442_0_0j9 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1442_0_0v (by simp) n1442_0_0t9
private theorem n1442_0_0j4 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1442_valid endpointValue1443_valid endpointPass1442_4
private theorem n1442_0_0j10 : SpanFeatureComponent (atomOwner ⟨1442,by decide⟩) 121 (⟨6738731,11059200,by decide,by decide⟩ : ℚ) (⟨1996839,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1442_valid endpointValue1443_valid endpointPass1442_10
theorem atomReplay1442 : Numerics.SpanFeatureBounds (atomOwner ⟨1442,by decide⟩) (atomSpan ⟨1442,by decide⟩) (atomLeft ⟨1442,by decide⟩) (atomRight ⟨1442,by decide⟩) := by
  have hs : atomSpan ⟨1442,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1442,by decide⟩ = (⟨6738731,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1442,by decide⟩ = (⟨1996839,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1442_0_0j0
  · exact n1442_0_0j1
  · exact n1442_0_0j2
  · exact n1442_0_0j3
  · exact n1442_0_0j4
  · exact n1442_0_0j5
  · exact n1442_0_0j6
  · exact n1442_0_0j7
  · exact n1442_0_0j8
  · exact n1442_0_0j9
  · exact n1442_0_0j10
private theorem n1443_0_0j0 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1443_0_0v (by simp) n1443_0_0t0
private theorem n1443_0_0j1 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1443_0_0v (by simp) n1443_0_0t1
private theorem n1443_0_0j2 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1443_0_0v (by simp) n1443_0_0t2
private theorem n1443_0_0j3 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1443_0_0v (by simp) n1443_0_0t3
private theorem n1443_0_0j5 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1443_0_0v (by simp) n1443_0_0t5
private theorem n1443_0_0j6 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1443_0_0v (fun _ => activeSpan121) n1443_0_0t6
private theorem n1443_0_0j7 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1443_0_0v (by simp) n1443_0_0t7
private theorem n1443_0_0j8 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1443_0_0v (by simp) n1443_0_0t8
private theorem n1443_0_0j9 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1443_0_0v (by simp) n1443_0_0t9
private theorem n1443_0_0j4 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1443_valid endpointValue1444_valid endpointPass1443_4
private theorem n1443_0_0j10 : SpanFeatureComponent (atomOwner ⟨1443,by decide⟩) 121 (⟨1996839,3276800,by decide,by decide⟩ : ℚ) (⟨842489,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1443_valid endpointValue1444_valid endpointPass1443_10
theorem atomReplay1443 : Numerics.SpanFeatureBounds (atomOwner ⟨1443,by decide⟩) (atomSpan ⟨1443,by decide⟩) (atomLeft ⟨1443,by decide⟩) (atomRight ⟨1443,by decide⟩) := by
  have hs : atomSpan ⟨1443,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1443,by decide⟩ = (⟨1996839,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1443,by decide⟩ = (⟨842489,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1443_0_0j0
  · exact n1443_0_0j1
  · exact n1443_0_0j2
  · exact n1443_0_0j3
  · exact n1443_0_0j4
  · exact n1443_0_0j5
  · exact n1443_0_0j6
  · exact n1443_0_0j7
  · exact n1443_0_0j8
  · exact n1443_0_0j9
  · exact n1443_0_0j10
private theorem n1444_0_0j0 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1444_0_0v (by simp) n1444_0_0t0
private theorem n1444_0_0j1 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1444_0_0v (by simp) n1444_0_0t1
private theorem n1444_0_0j2 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1444_0_0v (by simp) n1444_0_0t2
private theorem n1444_0_0j3 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1444_0_0v (by simp) n1444_0_0t3
private theorem n1444_0_0j5 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1444_0_0v (by simp) n1444_0_0t5
private theorem n1444_0_0j6 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1444_0_0v (fun _ => activeSpan121) n1444_0_0t6
private theorem n1444_0_0j7 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1444_0_0v (by simp) n1444_0_0t7
private theorem n1444_0_0j8 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1444_0_0v (by simp) n1444_0_0t8
private theorem n1444_0_0j9 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1444_0_0v (by simp) n1444_0_0t9
private theorem n1444_0_0j4 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1444_valid endpointValue1445_valid endpointPass1444_4
private theorem n1444_0_0j10 : SpanFeatureComponent (atomOwner ⟨1444,by decide⟩) 121 (⟨842489,1382400,by decide,by decide⟩ : ℚ) (⟨53923771,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1444_valid endpointValue1445_valid endpointPass1444_10
theorem atomReplay1444 : Numerics.SpanFeatureBounds (atomOwner ⟨1444,by decide⟩) (atomSpan ⟨1444,by decide⟩) (atomLeft ⟨1444,by decide⟩) (atomRight ⟨1444,by decide⟩) := by
  have hs : atomSpan ⟨1444,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1444,by decide⟩ = (⟨842489,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1444,by decide⟩ = (⟨53923771,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1444_0_0j0
  · exact n1444_0_0j1
  · exact n1444_0_0j2
  · exact n1444_0_0j3
  · exact n1444_0_0j4
  · exact n1444_0_0j5
  · exact n1444_0_0j6
  · exact n1444_0_0j7
  · exact n1444_0_0j8
  · exact n1444_0_0j9
  · exact n1444_0_0j10
private theorem n1445_0_0j0 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1445_0_0v (by simp) n1445_0_0t0
private theorem n1445_0_0j1 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1445_0_0v (by simp) n1445_0_0t1
private theorem n1445_0_0j2 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1445_0_0v (by simp) n1445_0_0t2
private theorem n1445_0_0j3 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1445_0_0v (by simp) n1445_0_0t3
private theorem n1445_0_0j5 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1445_0_0v (by simp) n1445_0_0t5
private theorem n1445_0_0j6 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1445_0_0v (fun _ => activeSpan121) n1445_0_0t6
private theorem n1445_0_0j7 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1445_0_0v (by simp) n1445_0_0t7
private theorem n1445_0_0j8 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1445_0_0v (by simp) n1445_0_0t8
private theorem n1445_0_0j9 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1445_0_0v (by simp) n1445_0_0t9
private theorem n1445_0_0j4 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1445_valid endpointValue1446_valid endpointPass1445_4
private theorem n1445_0_0j10 : SpanFeatureComponent (atomOwner ⟨1445,by decide⟩) 121 (⟨53923771,88473600,by decide,by decide⟩ : ℚ) (⟨249667,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1445_valid endpointValue1446_valid endpointPass1445_10
theorem atomReplay1445 : Numerics.SpanFeatureBounds (atomOwner ⟨1445,by decide⟩) (atomSpan ⟨1445,by decide⟩) (atomLeft ⟨1445,by decide⟩) (atomRight ⟨1445,by decide⟩) := by
  have hs : atomSpan ⟨1445,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1445,by decide⟩ = (⟨53923771,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1445,by decide⟩ = (⟨249667,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1445_0_0j0
  · exact n1445_0_0j1
  · exact n1445_0_0j2
  · exact n1445_0_0j3
  · exact n1445_0_0j4
  · exact n1445_0_0j5
  · exact n1445_0_0j6
  · exact n1445_0_0j7
  · exact n1445_0_0j8
  · exact n1445_0_0j9
  · exact n1445_0_0j10
private theorem n1446_0_0j0 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1446_0_0v (by simp) n1446_0_0t0
private theorem n1446_0_0j1 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1446_0_0v (by simp) n1446_0_0t1
private theorem n1446_0_0j2 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1446_0_0v (by simp) n1446_0_0t2
private theorem n1446_0_0j3 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1446_0_0v (by simp) n1446_0_0t3
private theorem n1446_0_0j5 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1446_0_0v (by simp) n1446_0_0t5
private theorem n1446_0_0j6 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1446_0_0v (fun _ => activeSpan121) n1446_0_0t6
private theorem n1446_0_0j7 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1446_0_0v (by simp) n1446_0_0t7
private theorem n1446_0_0j8 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1446_0_0v (by simp) n1446_0_0t8
private theorem n1446_0_0j9 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1446_0_0v (by simp) n1446_0_0t9
private theorem n1446_0_0j4 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1446_valid endpointValue1447_valid endpointPass1446_4
private theorem n1446_0_0j10 : SpanFeatureComponent (atomOwner ⟨1446,by decide⟩) 121 (⟨249667,409600,by decide,by decide⟩ : ℚ) (⟨53932193,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1446_valid endpointValue1447_valid endpointPass1446_10
theorem atomReplay1446 : Numerics.SpanFeatureBounds (atomOwner ⟨1446,by decide⟩) (atomSpan ⟨1446,by decide⟩) (atomLeft ⟨1446,by decide⟩) (atomRight ⟨1446,by decide⟩) := by
  have hs : atomSpan ⟨1446,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1446,by decide⟩ = (⟨249667,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1446,by decide⟩ = (⟨53932193,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1446_0_0j0
  · exact n1446_0_0j1
  · exact n1446_0_0j2
  · exact n1446_0_0j3
  · exact n1446_0_0j4
  · exact n1446_0_0j5
  · exact n1446_0_0j6
  · exact n1446_0_0j7
  · exact n1446_0_0j8
  · exact n1446_0_0j9
  · exact n1446_0_0j10
private theorem n1447_0_0j0 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1447_0_0v (by simp) n1447_0_0t0
private theorem n1447_0_0j1 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1447_0_0v (by simp) n1447_0_0t1
private theorem n1447_0_0j2 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1447_0_0v (by simp) n1447_0_0t2
private theorem n1447_0_0j3 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1447_0_0v (by simp) n1447_0_0t3
private theorem n1447_0_0j5 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1447_0_0v (by simp) n1447_0_0t5
private theorem n1447_0_0j6 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1447_0_0v (fun _ => activeSpan121) n1447_0_0t6
private theorem n1447_0_0j7 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1447_0_0v (by simp) n1447_0_0t7
private theorem n1447_0_0j8 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1447_0_0v (by simp) n1447_0_0t8
private theorem n1447_0_0j9 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1447_0_0v (by simp) n1447_0_0t9
private theorem n1447_0_0j4 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1447_valid endpointValue1448_valid endpointPass1447_4
private theorem n1447_0_0j10 : SpanFeatureComponent (atomOwner ⟨1447,by decide⟩) 121 (⟨53932193,88473600,by decide,by decide⟩ : ℚ) (⟨823,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1447_valid endpointValue1448_valid endpointPass1447_10
theorem atomReplay1447 : Numerics.SpanFeatureBounds (atomOwner ⟨1447,by decide⟩) (atomSpan ⟨1447,by decide⟩) (atomLeft ⟨1447,by decide⟩) (atomRight ⟨1447,by decide⟩) := by
  have hs : atomSpan ⟨1447,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1447,by decide⟩ = (⟨53932193,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1447,by decide⟩ = (⟨823,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1447_0_0j0
  · exact n1447_0_0j1
  · exact n1447_0_0j2
  · exact n1447_0_0j3
  · exact n1447_0_0j4
  · exact n1447_0_0j5
  · exact n1447_0_0j6
  · exact n1447_0_0j7
  · exact n1447_0_0j8
  · exact n1447_0_0j9
  · exact n1447_0_0j10
private theorem n1448_0_0j0 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1448_0_0v (by simp) n1448_0_0t0
private theorem n1448_0_0j1 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1448_0_0v (by simp) n1448_0_0t1
private theorem n1448_0_0j2 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1448_0_0v (by simp) n1448_0_0t2
private theorem n1448_0_0j3 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1448_0_0v (by simp) n1448_0_0t3
private theorem n1448_0_0j5 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1448_0_0v (by simp) n1448_0_0t5
private theorem n1448_0_0j6 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1448_0_0v (fun _ => activeSpan121) n1448_0_0t6
private theorem n1448_0_0j7 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1448_0_0v (by simp) n1448_0_0t7
private theorem n1448_0_0j8 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1448_0_0v (by simp) n1448_0_0t8
private theorem n1448_0_0j9 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1448_0_0v (by simp) n1448_0_0t9
private theorem n1448_0_0j4 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1448_valid endpointValue1449_valid endpointPass1448_4
private theorem n1448_0_0j10 : SpanFeatureComponent (atomOwner ⟨1448,by decide⟩) 121 (⟨823,1350,by decide,by decide⟩ : ℚ) (⟨1997773,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1448_valid endpointValue1449_valid endpointPass1448_10
theorem atomReplay1448 : Numerics.SpanFeatureBounds (atomOwner ⟨1448,by decide⟩) (atomSpan ⟨1448,by decide⟩) (atomLeft ⟨1448,by decide⟩) (atomRight ⟨1448,by decide⟩) := by
  have hs : atomSpan ⟨1448,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1448,by decide⟩ = (⟨823,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1448,by decide⟩ = (⟨1997773,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1448_0_0j0
  · exact n1448_0_0j1
  · exact n1448_0_0j2
  · exact n1448_0_0j3
  · exact n1448_0_0j4
  · exact n1448_0_0j5
  · exact n1448_0_0j6
  · exact n1448_0_0j7
  · exact n1448_0_0j8
  · exact n1448_0_0j9
  · exact n1448_0_0j10
private theorem n1449_0_0j0 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1449_0_0v (by simp) n1449_0_0t0
private theorem n1449_0_0j1 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1449_0_0v (by simp) n1449_0_0t1
private theorem n1449_0_0j2 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1449_0_0v (by simp) n1449_0_0t2
private theorem n1449_0_0j3 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1449_0_0v (by simp) n1449_0_0t3
private theorem n1449_0_0j5 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1449_0_0v (by simp) n1449_0_0t5
private theorem n1449_0_0j6 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1449_0_0v (fun _ => activeSpan121) n1449_0_0t6
private theorem n1449_0_0j7 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1449_0_0v (by simp) n1449_0_0t7
private theorem n1449_0_0j8 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1449_0_0v (by simp) n1449_0_0t8
private theorem n1449_0_0j9 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1449_0_0v (by simp) n1449_0_0t9
private theorem n1449_0_0j4 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1449_valid endpointValue1450_valid endpointPass1449_4
private theorem n1449_0_0j10 : SpanFeatureComponent (atomOwner ⟨1449,by decide⟩) 121 (⟨1997773,3276800,by decide,by decide⟩ : ℚ) (⟨6742927,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1449_valid endpointValue1450_valid endpointPass1449_10
theorem atomReplay1449 : Numerics.SpanFeatureBounds (atomOwner ⟨1449,by decide⟩) (atomSpan ⟨1449,by decide⟩) (atomLeft ⟨1449,by decide⟩) (atomRight ⟨1449,by decide⟩) := by
  have hs : atomSpan ⟨1449,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1449,by decide⟩ = (⟨1997773,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1449,by decide⟩ = (⟨6742927,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1449_0_0j0
  · exact n1449_0_0j1
  · exact n1449_0_0j2
  · exact n1449_0_0j3
  · exact n1449_0_0j4
  · exact n1449_0_0j5
  · exact n1449_0_0j6
  · exact n1449_0_0j7
  · exact n1449_0_0j8
  · exact n1449_0_0j9
  · exact n1449_0_0j10
private theorem n1450_0_0j0 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1450_0_0v (by simp) n1450_0_0t0
private theorem n1450_0_0j1 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1450_0_0v (by simp) n1450_0_0t1
private theorem n1450_0_0j2 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1450_0_0v (by simp) n1450_0_0t2
private theorem n1450_0_0j3 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1450_0_0v (by simp) n1450_0_0t3
private theorem n1450_0_0j5 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1450_0_0v (by simp) n1450_0_0t5
private theorem n1450_0_0j6 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1450_0_0v (fun _ => activeSpan121) n1450_0_0t6
private theorem n1450_0_0j7 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1450_0_0v (by simp) n1450_0_0t7
private theorem n1450_0_0j8 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1450_0_0v (by simp) n1450_0_0t8
private theorem n1450_0_0j9 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1450_0_0v (by simp) n1450_0_0t9
private theorem n1450_0_0j4 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1450_valid endpointValue1451_valid endpointPass1450_4
private theorem n1450_0_0j10 : SpanFeatureComponent (atomOwner ⟨1450,by decide⟩) 121 (⟨6742927,11059200,by decide,by decide⟩ : ℚ) (⟨31221,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1450_valid endpointValue1451_valid endpointPass1450_10
theorem atomReplay1450 : Numerics.SpanFeatureBounds (atomOwner ⟨1450,by decide⟩) (atomSpan ⟨1450,by decide⟩) (atomLeft ⟨1450,by decide⟩) (atomRight ⟨1450,by decide⟩) := by
  have hs : atomSpan ⟨1450,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1450,by decide⟩ = (⟨6742927,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1450,by decide⟩ = (⟨31221,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1450_0_0j0
  · exact n1450_0_0j1
  · exact n1450_0_0j2
  · exact n1450_0_0j3
  · exact n1450_0_0j4
  · exact n1450_0_0j5
  · exact n1450_0_0j6
  · exact n1450_0_0j7
  · exact n1450_0_0j8
  · exact n1450_0_0j9
  · exact n1450_0_0j10
private theorem n1451_0_0j0 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1451_0_0v (by simp) n1451_0_0t0
private theorem n1451_0_0j1 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1451_0_0v (by simp) n1451_0_0t1
private theorem n1451_0_0j2 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1451_0_0v (by simp) n1451_0_0t2
private theorem n1451_0_0j3 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1451_0_0v (by simp) n1451_0_0t3
private theorem n1451_0_0j5 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1451_0_0v (by simp) n1451_0_0t5
private theorem n1451_0_0j6 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1451_0_0v (fun _ => activeSpan121) n1451_0_0t6
private theorem n1451_0_0j7 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1451_0_0v (by simp) n1451_0_0t7
private theorem n1451_0_0j8 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1451_0_0v (by simp) n1451_0_0t8
private theorem n1451_0_0j9 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1451_0_0v (by simp) n1451_0_0t9
private theorem n1451_0_0j4 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1451_valid endpointValue1452_valid endpointPass1451_4
private theorem n1451_0_0j10 : SpanFeatureComponent (atomOwner ⟨1451,by decide⟩) 121 (⟨31221,51200,by decide,by decide⟩ : ℚ) (⟨6744437,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1451_valid endpointValue1452_valid endpointPass1451_10
theorem atomReplay1451 : Numerics.SpanFeatureBounds (atomOwner ⟨1451,by decide⟩) (atomSpan ⟨1451,by decide⟩) (atomLeft ⟨1451,by decide⟩) (atomRight ⟨1451,by decide⟩) := by
  have hs : atomSpan ⟨1451,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1451,by decide⟩ = (⟨31221,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1451,by decide⟩ = (⟨6744437,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1451_0_0j0
  · exact n1451_0_0j1
  · exact n1451_0_0j2
  · exact n1451_0_0j3
  · exact n1451_0_0j4
  · exact n1451_0_0j5
  · exact n1451_0_0j6
  · exact n1451_0_0j7
  · exact n1451_0_0j8
  · exact n1451_0_0j9
  · exact n1451_0_0j10
private theorem n1452_0_0j0 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1452_0_0v (by simp) n1452_0_0t0
private theorem n1452_0_0j1 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1452_0_0v (by simp) n1452_0_0t1
private theorem n1452_0_0j2 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1452_0_0v (by simp) n1452_0_0t2
private theorem n1452_0_0j3 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1452_0_0v (by simp) n1452_0_0t3
private theorem n1452_0_0j5 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1452_0_0v (by simp) n1452_0_0t5
private theorem n1452_0_0j6 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1452_0_0v (fun _ => activeSpan121) n1452_0_0t6
private theorem n1452_0_0j7 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1452_0_0v (by simp) n1452_0_0t7
private theorem n1452_0_0j8 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1452_0_0v (by simp) n1452_0_0t8
private theorem n1452_0_0j9 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1452_0_0v (by simp) n1452_0_0t9
private theorem n1452_0_0j4 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1452_valid endpointValue1453_valid endpointPass1452_4
private theorem n1452_0_0j10 : SpanFeatureComponent (atomOwner ⟨1452,by decide⟩) 121 (⟨6744437,11059200,by decide,by decide⟩ : ℚ) (⟨105391,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1452_valid endpointValue1453_valid endpointPass1452_10
theorem atomReplay1452 : Numerics.SpanFeatureBounds (atomOwner ⟨1452,by decide⟩) (atomSpan ⟨1452,by decide⟩) (atomLeft ⟨1452,by decide⟩) (atomRight ⟨1452,by decide⟩) := by
  have hs : atomSpan ⟨1452,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1452,by decide⟩ = (⟨6744437,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1452,by decide⟩ = (⟨105391,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1452_0_0j0
  · exact n1452_0_0j1
  · exact n1452_0_0j2
  · exact n1452_0_0j3
  · exact n1452_0_0j4
  · exact n1452_0_0j5
  · exact n1452_0_0j6
  · exact n1452_0_0j7
  · exact n1452_0_0j8
  · exact n1452_0_0j9
  · exact n1452_0_0j10
private theorem n1453_0_0j0 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1453_0_0v (by simp) n1453_0_0t0
private theorem n1453_0_0j1 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1453_0_0v (by simp) n1453_0_0t1
private theorem n1453_0_0j2 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1453_0_0v (by simp) n1453_0_0t2
private theorem n1453_0_0j3 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1453_0_0v (by simp) n1453_0_0t3
private theorem n1453_0_0j5 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1453_0_0v (by simp) n1453_0_0t5
private theorem n1453_0_0j6 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1453_0_0v (fun _ => activeSpan121) n1453_0_0t6
private theorem n1453_0_0j7 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1453_0_0v (by simp) n1453_0_0t7
private theorem n1453_0_0j8 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1453_0_0v (by simp) n1453_0_0t8
private theorem n1453_0_0j9 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1453_0_0v (by simp) n1453_0_0t9
private theorem n1453_0_0j4 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1453_valid endpointValue1454_valid endpointPass1453_4
private theorem n1453_0_0j10 : SpanFeatureComponent (atomOwner ⟨1453,by decide⟩) 121 (⟨105391,172800,by decide,by decide⟩ : ℚ) (⟨843229,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1453_valid endpointValue1454_valid endpointPass1453_10
theorem atomReplay1453 : Numerics.SpanFeatureBounds (atomOwner ⟨1453,by decide⟩) (atomSpan ⟨1453,by decide⟩) (atomLeft ⟨1453,by decide⟩) (atomRight ⟨1453,by decide⟩) := by
  have hs : atomSpan ⟨1453,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1453,by decide⟩ = (⟨105391,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1453,by decide⟩ = (⟨843229,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1453_0_0j0
  · exact n1453_0_0j1
  · exact n1453_0_0j2
  · exact n1453_0_0j3
  · exact n1453_0_0j4
  · exact n1453_0_0j5
  · exact n1453_0_0j6
  · exact n1453_0_0j7
  · exact n1453_0_0j8
  · exact n1453_0_0j9
  · exact n1453_0_0j10
private theorem n1454_0_0j0 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1454_0_0v (by simp) n1454_0_0t0
private theorem n1454_0_0j1 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1454_0_0v (by simp) n1454_0_0t1
private theorem n1454_0_0j2 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1454_0_0v (by simp) n1454_0_0t2
private theorem n1454_0_0j3 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1454_0_0v (by simp) n1454_0_0t3
private theorem n1454_0_0j5 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1454_0_0v (by simp) n1454_0_0t5
private theorem n1454_0_0j6 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes121) n1454_0_0v (fun _ => activeSpan121) n1454_0_0t6
private theorem n1454_0_0j7 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1454_0_0v (by simp) n1454_0_0t7
private theorem n1454_0_0j8 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1454_0_0v (by simp) n1454_0_0t8
private theorem n1454_0_0j9 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1454_0_0v (by simp) n1454_0_0t9
private theorem n1454_0_0j4 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion128.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1454_valid endpointValue1455_valid endpointPass1454_4
private theorem n1454_0_0j10 : SpanFeatureComponent (atomOwner ⟨1454,by decide⟩) 121 (⟨843229,1382400,by decide,by decide⟩ : ℚ) (⟨61,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion376.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1454_valid endpointValue1455_valid endpointPass1454_10
theorem atomReplay1454 : Numerics.SpanFeatureBounds (atomOwner ⟨1454,by decide⟩) (atomSpan ⟨1454,by decide⟩) (atomLeft ⟨1454,by decide⟩) (atomRight ⟨1454,by decide⟩) := by
  have hs : atomSpan ⟨1454,by decide⟩ = 121 := by decide +kernel
  have hl : atomLeft ⟨1454,by decide⟩ = (⟨843229,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1454,by decide⟩ = (⟨61,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1454_0_0j0
  · exact n1454_0_0j1
  · exact n1454_0_0j2
  · exact n1454_0_0j3
  · exact n1454_0_0j4
  · exact n1454_0_0j5
  · exact n1454_0_0j6
  · exact n1454_0_0j7
  · exact n1454_0_0j8
  · exact n1454_0_0j9
  · exact n1454_0_0j10
private theorem n1455_0_0j0 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1455_0_0v (by simp) n1455_0_0t0
private theorem n1455_0_0j1 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1455_0_0v (by simp) n1455_0_0t1
private theorem n1455_0_0j2 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1455_0_0v (by simp) n1455_0_0t2
private theorem n1455_0_0j3 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1455_0_0v (by simp) n1455_0_0t3
private theorem n1455_0_0j5 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1455_0_0v (by simp) n1455_0_0t5
private theorem n1455_0_0j6 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1455_0_0v (fun _ => activeSpan122) n1455_0_0t6
private theorem n1455_0_0j7 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1455_0_0v (by simp) n1455_0_0t7
private theorem n1455_0_0j8 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1455_0_0v (by simp) n1455_0_0t8
private theorem n1455_0_0j9 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1455_0_0v (by simp) n1455_0_0t9
private theorem n1455_0_0j4 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1455_valid endpointValue1456_valid endpointPass1455_4
private theorem n1455_0_0j10 : SpanFeatureComponent (atomOwner ⟨1455,by decide⟩) 122 (⟨61,100,by decide,by decide⟩ : ℚ) (⟨843299,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1455_valid endpointValue1456_valid endpointPass1455_10
theorem atomReplay1455 : Numerics.SpanFeatureBounds (atomOwner ⟨1455,by decide⟩) (atomSpan ⟨1455,by decide⟩) (atomLeft ⟨1455,by decide⟩) (atomRight ⟨1455,by decide⟩) := by
  have hs : atomSpan ⟨1455,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1455,by decide⟩ = (⟨61,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1455,by decide⟩ = (⟨843299,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1455_0_0j0
  · exact n1455_0_0j1
  · exact n1455_0_0j2
  · exact n1455_0_0j3
  · exact n1455_0_0j4
  · exact n1455_0_0j5
  · exact n1455_0_0j6
  · exact n1455_0_0j7
  · exact n1455_0_0j8
  · exact n1455_0_0j9
  · exact n1455_0_0j10
private theorem n1456_0_0j0 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1456_0_0v (by simp) n1456_0_0t0
private theorem n1456_0_0j1 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1456_0_0v (by simp) n1456_0_0t1
private theorem n1456_0_0j2 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1456_0_0v (by simp) n1456_0_0t2
private theorem n1456_0_0j3 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1456_0_0v (by simp) n1456_0_0t3
private theorem n1456_0_0j5 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1456_0_0v (by simp) n1456_0_0t5
private theorem n1456_0_0j6 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1456_0_0v (fun _ => activeSpan122) n1456_0_0t6
private theorem n1456_0_0j7 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1456_0_0v (by simp) n1456_0_0t7
private theorem n1456_0_0j8 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1456_0_0v (by simp) n1456_0_0t8
private theorem n1456_0_0j9 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1456_0_0v (by simp) n1456_0_0t9
private theorem n1456_0_0j4 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1456_valid endpointValue1457_valid endpointPass1456_4
private theorem n1456_0_0j10 : SpanFeatureComponent (atomOwner ⟨1456,by decide⟩) 122 (⟨843299,1382400,by decide,by decide⟩ : ℚ) (⟨4217,6912,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1456_valid endpointValue1457_valid endpointPass1456_10
theorem atomReplay1456 : Numerics.SpanFeatureBounds (atomOwner ⟨1456,by decide⟩) (atomSpan ⟨1456,by decide⟩) (atomLeft ⟨1456,by decide⟩) (atomRight ⟨1456,by decide⟩) := by
  have hs : atomSpan ⟨1456,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1456,by decide⟩ = (⟨843299,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1456,by decide⟩ = (⟨4217,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1456_0_0j0
  · exact n1456_0_0j1
  · exact n1456_0_0j2
  · exact n1456_0_0j3
  · exact n1456_0_0j4
  · exact n1456_0_0j5
  · exact n1456_0_0j6
  · exact n1456_0_0j7
  · exact n1456_0_0j8
  · exact n1456_0_0j9
  · exact n1456_0_0j10
private theorem n1457_0_0j0 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1457_0_0v (by simp) n1457_0_0t0
private theorem n1457_0_0j1 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1457_0_0v (by simp) n1457_0_0t1
private theorem n1457_0_0j2 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1457_0_0v (by simp) n1457_0_0t2
private theorem n1457_0_0j3 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1457_0_0v (by simp) n1457_0_0t3
private theorem n1457_0_0j5 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1457_0_0v (by simp) n1457_0_0t5
private theorem n1457_0_0j6 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1457_0_0v (fun _ => activeSpan122) n1457_0_0t6
private theorem n1457_0_0j7 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1457_0_0v (by simp) n1457_0_0t7
private theorem n1457_0_0j8 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1457_0_0v (by simp) n1457_0_0t8
private theorem n1457_0_0j9 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1457_0_0v (by simp) n1457_0_0t9
private theorem n1457_0_0j4 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1457_valid endpointValue1458_valid endpointPass1457_4
private theorem n1457_0_0j10 : SpanFeatureComponent (atomOwner ⟨1457,by decide⟩) 122 (⟨4217,6912,by decide,by decide⟩ : ℚ) (⟨6747787,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1457_valid endpointValue1458_valid endpointPass1457_10
theorem atomReplay1457 : Numerics.SpanFeatureBounds (atomOwner ⟨1457,by decide⟩) (atomSpan ⟨1457,by decide⟩) (atomLeft ⟨1457,by decide⟩) (atomRight ⟨1457,by decide⟩) := by
  have hs : atomSpan ⟨1457,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1457,by decide⟩ = (⟨4217,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1457,by decide⟩ = (⟨6747787,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1457_0_0j0
  · exact n1457_0_0j1
  · exact n1457_0_0j2
  · exact n1457_0_0j3
  · exact n1457_0_0j4
  · exact n1457_0_0j5
  · exact n1457_0_0j6
  · exact n1457_0_0j7
  · exact n1457_0_0j8
  · exact n1457_0_0j9
  · exact n1457_0_0j10
private theorem n1458_0_0j0 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1458_0_0v (by simp) n1458_0_0t0
private theorem n1458_0_0j1 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1458_0_0v (by simp) n1458_0_0t1
private theorem n1458_0_0j2 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1458_0_0v (by simp) n1458_0_0t2
private theorem n1458_0_0j3 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1458_0_0v (by simp) n1458_0_0t3
private theorem n1458_0_0j5 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1458_0_0v (by simp) n1458_0_0t5
private theorem n1458_0_0j6 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1458_0_0v (fun _ => activeSpan122) n1458_0_0t6
private theorem n1458_0_0j7 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1458_0_0v (by simp) n1458_0_0t7
private theorem n1458_0_0j8 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1458_0_0v (by simp) n1458_0_0t8
private theorem n1458_0_0j9 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1458_0_0v (by simp) n1458_0_0t9
private theorem n1458_0_0j4 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1458_valid endpointValue1459_valid endpointPass1458_4
private theorem n1458_0_0j10 : SpanFeatureComponent (atomOwner ⟨1458,by decide⟩) 122 (⟨6747787,11059200,by decide,by decide⟩ : ℚ) (⟨31243,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1458_valid endpointValue1459_valid endpointPass1458_10
theorem atomReplay1458 : Numerics.SpanFeatureBounds (atomOwner ⟨1458,by decide⟩) (atomSpan ⟨1458,by decide⟩) (atomLeft ⟨1458,by decide⟩) (atomRight ⟨1458,by decide⟩) := by
  have hs : atomSpan ⟨1458,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1458,by decide⟩ = (⟨6747787,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1458,by decide⟩ = (⟨31243,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1458_0_0j0
  · exact n1458_0_0j1
  · exact n1458_0_0j2
  · exact n1458_0_0j3
  · exact n1458_0_0j4
  · exact n1458_0_0j5
  · exact n1458_0_0j6
  · exact n1458_0_0j7
  · exact n1458_0_0j8
  · exact n1458_0_0j9
  · exact n1458_0_0j10
private theorem n1459_0_0j0 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1459_0_0v (by simp) n1459_0_0t0
private theorem n1459_0_0j1 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1459_0_0v (by simp) n1459_0_0t1
private theorem n1459_0_0j2 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1459_0_0v (by simp) n1459_0_0t2
private theorem n1459_0_0j3 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1459_0_0v (by simp) n1459_0_0t3
private theorem n1459_0_0j5 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1459_0_0v (by simp) n1459_0_0t5
private theorem n1459_0_0j6 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1459_0_0v (fun _ => activeSpan122) n1459_0_0t6
private theorem n1459_0_0j7 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1459_0_0v (by simp) n1459_0_0t7
private theorem n1459_0_0j8 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1459_0_0v (by simp) n1459_0_0t8
private theorem n1459_0_0j9 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1459_0_0v (by simp) n1459_0_0t9
private theorem n1459_0_0j4 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1459_valid endpointValue1460_valid endpointPass1459_4
private theorem n1459_0_0j10 : SpanFeatureComponent (atomOwner ⟨1459,by decide⟩) 122 (⟨31243,51200,by decide,by decide⟩ : ℚ) (⟨10798207,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1459_valid endpointValue1460_valid endpointPass1459_10
theorem atomReplay1459 : Numerics.SpanFeatureBounds (atomOwner ⟨1459,by decide⟩) (atomSpan ⟨1459,by decide⟩) (atomLeft ⟨1459,by decide⟩) (atomRight ⟨1459,by decide⟩) := by
  have hs : atomSpan ⟨1459,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1459,by decide⟩ = (⟨31243,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1459,by decide⟩ = (⟨10798207,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1459_0_0j0
  · exact n1459_0_0j1
  · exact n1459_0_0j2
  · exact n1459_0_0j3
  · exact n1459_0_0j4
  · exact n1459_0_0j5
  · exact n1459_0_0j6
  · exact n1459_0_0j7
  · exact n1459_0_0j8
  · exact n1459_0_0j9
  · exact n1459_0_0j10
private theorem n1460_0_0j0 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1460_0_0v (by simp) n1460_0_0t0
private theorem n1460_0_0j1 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1460_0_0v (by simp) n1460_0_0t1
private theorem n1460_0_0j2 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1460_0_0v (by simp) n1460_0_0t2
private theorem n1460_0_0j3 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1460_0_0v (by simp) n1460_0_0t3
private theorem n1460_0_0j5 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1460_0_0v (by simp) n1460_0_0t5
private theorem n1460_0_0j6 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1460_0_0v (fun _ => activeSpan122) n1460_0_0t6
private theorem n1460_0_0j7 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1460_0_0v (by simp) n1460_0_0t7
private theorem n1460_0_0j8 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1460_0_0v (by simp) n1460_0_0t8
private theorem n1460_0_0j9 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1460_0_0v (by simp) n1460_0_0t9
private theorem n1460_0_0j4 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1460_valid endpointValue1461_valid endpointPass1460_4
private theorem n1460_0_0j10 : SpanFeatureComponent (atomOwner ⟨1460,by decide⟩) 122 (⟨10798207,17694720,by decide,by decide⟩ : ℚ) (⟨6749297,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1460_valid endpointValue1461_valid endpointPass1460_10
theorem atomReplay1460 : Numerics.SpanFeatureBounds (atomOwner ⟨1460,by decide⟩) (atomSpan ⟨1460,by decide⟩) (atomLeft ⟨1460,by decide⟩) (atomRight ⟨1460,by decide⟩) := by
  have hs : atomSpan ⟨1460,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1460,by decide⟩ = (⟨10798207,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1460,by decide⟩ = (⟨6749297,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1460_0_0j0
  · exact n1460_0_0j1
  · exact n1460_0_0j2
  · exact n1460_0_0j3
  · exact n1460_0_0j4
  · exact n1460_0_0j5
  · exact n1460_0_0j6
  · exact n1460_0_0j7
  · exact n1460_0_0j8
  · exact n1460_0_0j9
  · exact n1460_0_0j10
private theorem n1461_0_0j0 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1461_0_0v (by simp) n1461_0_0t0
private theorem n1461_0_0j1 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1461_0_0v (by simp) n1461_0_0t1
private theorem n1461_0_0j2 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1461_0_0v (by simp) n1461_0_0t2
private theorem n1461_0_0j3 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1461_0_0v (by simp) n1461_0_0t3
private theorem n1461_0_0j5 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1461_0_0v (by simp) n1461_0_0t5
private theorem n1461_0_0j6 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1461_0_0v (fun _ => activeSpan122) n1461_0_0t6
private theorem n1461_0_0j7 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1461_0_0v (by simp) n1461_0_0t7
private theorem n1461_0_0j8 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1461_0_0v (by simp) n1461_0_0t8
private theorem n1461_0_0j9 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1461_0_0v (by simp) n1461_0_0t9
private theorem n1461_0_0j4 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1461_valid endpointValue1462_valid endpointPass1461_4
private theorem n1461_0_0j10 : SpanFeatureComponent (atomOwner ⟨1461,by decide⟩) 122 (⟨6749297,11059200,by decide,by decide⟩ : ℚ) (⟨1999923,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1461_valid endpointValue1462_valid endpointPass1461_10
theorem atomReplay1461 : Numerics.SpanFeatureBounds (atomOwner ⟨1461,by decide⟩) (atomSpan ⟨1461,by decide⟩) (atomLeft ⟨1461,by decide⟩) (atomRight ⟨1461,by decide⟩) := by
  have hs : atomSpan ⟨1461,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1461,by decide⟩ = (⟨6749297,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1461,by decide⟩ = (⟨1999923,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1461_0_0j0
  · exact n1461_0_0j1
  · exact n1461_0_0j2
  · exact n1461_0_0j3
  · exact n1461_0_0j4
  · exact n1461_0_0j5
  · exact n1461_0_0j6
  · exact n1461_0_0j7
  · exact n1461_0_0j8
  · exact n1461_0_0j9
  · exact n1461_0_0j10
private theorem n1462_0_0j0 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1462_0_0v (by simp) n1462_0_0t0
private theorem n1462_0_0j1 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1462_0_0v (by simp) n1462_0_0t1
private theorem n1462_0_0j2 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1462_0_0v (by simp) n1462_0_0t2
private theorem n1462_0_0j3 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1462_0_0v (by simp) n1462_0_0t3
private theorem n1462_0_0j5 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1462_0_0v (by simp) n1462_0_0t5
private theorem n1462_0_0j6 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1462_0_0v (fun _ => activeSpan122) n1462_0_0t6
private theorem n1462_0_0j7 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1462_0_0v (by simp) n1462_0_0t7
private theorem n1462_0_0j8 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1462_0_0v (by simp) n1462_0_0t8
private theorem n1462_0_0j9 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1462_0_0v (by simp) n1462_0_0t9
private theorem n1462_0_0j4 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1462_valid endpointValue1463_valid endpointPass1462_4
private theorem n1462_0_0j10 : SpanFeatureComponent (atomOwner ⟨1462,by decide⟩) 122 (⟨1999923,3276800,by decide,by decide⟩ : ℚ) (⟨412,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1462_valid endpointValue1463_valid endpointPass1462_10
theorem atomReplay1462 : Numerics.SpanFeatureBounds (atomOwner ⟨1462,by decide⟩) (atomSpan ⟨1462,by decide⟩) (atomLeft ⟨1462,by decide⟩) (atomRight ⟨1462,by decide⟩) := by
  have hs : atomSpan ⟨1462,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1462,by decide⟩ = (⟨1999923,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1462,by decide⟩ = (⟨412,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1462_0_0j0
  · exact n1462_0_0j1
  · exact n1462_0_0j2
  · exact n1462_0_0j3
  · exact n1462_0_0j4
  · exact n1462_0_0j5
  · exact n1462_0_0j6
  · exact n1462_0_0j7
  · exact n1462_0_0j8
  · exact n1462_0_0j9
  · exact n1462_0_0j10
private theorem n1463_0_0j0 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1463_0_0v (by simp) n1463_0_0t0
private theorem n1463_0_0j1 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1463_0_0v (by simp) n1463_0_0t1
private theorem n1463_0_0j2 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1463_0_0v (by simp) n1463_0_0t2
private theorem n1463_0_0j3 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1463_0_0v (by simp) n1463_0_0t3
private theorem n1463_0_0j5 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1463_0_0v (by simp) n1463_0_0t5
private theorem n1463_0_0j6 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1463_0_0v (fun _ => activeSpan122) n1463_0_0t6
private theorem n1463_0_0j7 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1463_0_0v (by simp) n1463_0_0t7
private theorem n1463_0_0j8 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1463_0_0v (by simp) n1463_0_0t8
private theorem n1463_0_0j9 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1463_0_0v (by simp) n1463_0_0t9
private theorem n1463_0_0j4 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1463_valid endpointValue1464_valid endpointPass1463_4
private theorem n1463_0_0j10 : SpanFeatureComponent (atomOwner ⟨1463,by decide⟩) 122 (⟨412,675,by decide,by decide⟩ : ℚ) (⟨54005599,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1463_valid endpointValue1464_valid endpointPass1463_10
theorem atomReplay1463 : Numerics.SpanFeatureBounds (atomOwner ⟨1463,by decide⟩) (atomSpan ⟨1463,by decide⟩) (atomLeft ⟨1463,by decide⟩) (atomRight ⟨1463,by decide⟩) := by
  have hs : atomSpan ⟨1463,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1463,by decide⟩ = (⟨412,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1463,by decide⟩ = (⟨54005599,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1463_0_0j0
  · exact n1463_0_0j1
  · exact n1463_0_0j2
  · exact n1463_0_0j3
  · exact n1463_0_0j4
  · exact n1463_0_0j5
  · exact n1463_0_0j6
  · exact n1463_0_0j7
  · exact n1463_0_0j8
  · exact n1463_0_0j9
  · exact n1463_0_0j10
private theorem n1464_0_0j0 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1464_0_0v (by simp) n1464_0_0t0
private theorem n1464_0_0j1 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1464_0_0v (by simp) n1464_0_0t1
private theorem n1464_0_0j2 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1464_0_0v (by simp) n1464_0_0t2
private theorem n1464_0_0j3 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1464_0_0v (by simp) n1464_0_0t3
private theorem n1464_0_0j5 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1464_0_0v (by simp) n1464_0_0t5
private theorem n1464_0_0j6 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1464_0_0v (fun _ => activeSpan122) n1464_0_0t6
private theorem n1464_0_0j7 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1464_0_0v (by simp) n1464_0_0t7
private theorem n1464_0_0j8 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1464_0_0v (by simp) n1464_0_0t8
private theorem n1464_0_0j9 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1464_0_0v (by simp) n1464_0_0t9
private theorem n1464_0_0j4 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1464_valid endpointValue1465_valid endpointPass1464_4
private theorem n1464_0_0j10 : SpanFeatureComponent (atomOwner ⟨1464,by decide⟩) 122 (⟨54005599,88473600,by decide,by decide⟩ : ℚ) (⟨50009,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1464_valid endpointValue1465_valid endpointPass1464_10
theorem atomReplay1464 : Numerics.SpanFeatureBounds (atomOwner ⟨1464,by decide⟩) (atomSpan ⟨1464,by decide⟩) (atomLeft ⟨1464,by decide⟩) (atomRight ⟨1464,by decide⟩) := by
  have hs : atomSpan ⟨1464,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1464,by decide⟩ = (⟨54005599,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1464,by decide⟩ = (⟨50009,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1464_0_0j0
  · exact n1464_0_0j1
  · exact n1464_0_0j2
  · exact n1464_0_0j3
  · exact n1464_0_0j4
  · exact n1464_0_0j5
  · exact n1464_0_0j6
  · exact n1464_0_0j7
  · exact n1464_0_0j8
  · exact n1464_0_0j9
  · exact n1464_0_0j10
private theorem n1465_0_0j0 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1465_0_0v (by simp) n1465_0_0t0
private theorem n1465_0_0j1 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1465_0_0v (by simp) n1465_0_0t1
private theorem n1465_0_0j2 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1465_0_0v (by simp) n1465_0_0t2
private theorem n1465_0_0j3 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1465_0_0v (by simp) n1465_0_0t3
private theorem n1465_0_0j5 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1465_0_0v (by simp) n1465_0_0t5
private theorem n1465_0_0j6 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1465_0_0v (fun _ => activeSpan122) n1465_0_0t6
private theorem n1465_0_0j7 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1465_0_0v (by simp) n1465_0_0t7
private theorem n1465_0_0j8 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1465_0_0v (by simp) n1465_0_0t8
private theorem n1465_0_0j9 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1465_0_0v (by simp) n1465_0_0t9
private theorem n1465_0_0j4 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1465_valid endpointValue1466_valid endpointPass1465_4
private theorem n1465_0_0j10 : SpanFeatureComponent (atomOwner ⟨1465,by decide⟩) 122 (⟨50009,81920,by decide,by decide⟩ : ℚ) (⟨54014021,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1465_valid endpointValue1466_valid endpointPass1465_10
theorem atomReplay1465 : Numerics.SpanFeatureBounds (atomOwner ⟨1465,by decide⟩) (atomSpan ⟨1465,by decide⟩) (atomLeft ⟨1465,by decide⟩) (atomRight ⟨1465,by decide⟩) := by
  have hs : atomSpan ⟨1465,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1465,by decide⟩ = (⟨50009,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1465,by decide⟩ = (⟨54014021,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1465_0_0j0
  · exact n1465_0_0j1
  · exact n1465_0_0j2
  · exact n1465_0_0j3
  · exact n1465_0_0j4
  · exact n1465_0_0j5
  · exact n1465_0_0j6
  · exact n1465_0_0j7
  · exact n1465_0_0j8
  · exact n1465_0_0j9
  · exact n1465_0_0j10
private theorem n1466_0_0j0 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1466_0_0v (by simp) n1466_0_0t0
private theorem n1466_0_0j1 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1466_0_0v (by simp) n1466_0_0t1
private theorem n1466_0_0j2 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1466_0_0v (by simp) n1466_0_0t2
private theorem n1466_0_0j3 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1466_0_0v (by simp) n1466_0_0t3
private theorem n1466_0_0j5 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1466_0_0v (by simp) n1466_0_0t5
private theorem n1466_0_0j6 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1466_0_0v (fun _ => activeSpan122) n1466_0_0t6
private theorem n1466_0_0j7 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1466_0_0v (by simp) n1466_0_0t7
private theorem n1466_0_0j8 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1466_0_0v (by simp) n1466_0_0t8
private theorem n1466_0_0j9 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1466_0_0v (by simp) n1466_0_0t9
private theorem n1466_0_0j4 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1466_valid endpointValue1467_valid endpointPass1466_4
private theorem n1466_0_0j10 : SpanFeatureComponent (atomOwner ⟨1466,by decide⟩) 122 (⟨54014021,88473600,by decide,by decide⟩ : ℚ) (⟨844039,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1466_valid endpointValue1467_valid endpointPass1466_10
theorem atomReplay1466 : Numerics.SpanFeatureBounds (atomOwner ⟨1466,by decide⟩) (atomSpan ⟨1466,by decide⟩) (atomLeft ⟨1466,by decide⟩) (atomRight ⟨1466,by decide⟩) := by
  have hs : atomSpan ⟨1466,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1466,by decide⟩ = (⟨54014021,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1466,by decide⟩ = (⟨844039,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1466_0_0j0
  · exact n1466_0_0j1
  · exact n1466_0_0j2
  · exact n1466_0_0j3
  · exact n1466_0_0j4
  · exact n1466_0_0j5
  · exact n1466_0_0j6
  · exact n1466_0_0j7
  · exact n1466_0_0j8
  · exact n1466_0_0j9
  · exact n1466_0_0j10
private theorem n1467_0_0j0 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1467_0_0v (by simp) n1467_0_0t0
private theorem n1467_0_0j1 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1467_0_0v (by simp) n1467_0_0t1
private theorem n1467_0_0j2 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1467_0_0v (by simp) n1467_0_0t2
private theorem n1467_0_0j3 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1467_0_0v (by simp) n1467_0_0t3
private theorem n1467_0_0j5 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1467_0_0v (by simp) n1467_0_0t5
private theorem n1467_0_0j6 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1467_0_0v (fun _ => activeSpan122) n1467_0_0t6
private theorem n1467_0_0j7 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1467_0_0v (by simp) n1467_0_0t7
private theorem n1467_0_0j8 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1467_0_0v (by simp) n1467_0_0t8
private theorem n1467_0_0j9 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1467_0_0v (by simp) n1467_0_0t9
private theorem n1467_0_0j4 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1467_valid endpointValue1468_valid endpointPass1467_4
private theorem n1467_0_0j10 : SpanFeatureComponent (atomOwner ⟨1467,by decide⟩) 122 (⟨844039,1382400,by decide,by decide⟩ : ℚ) (⟨2000857,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1467_valid endpointValue1468_valid endpointPass1467_10
theorem atomReplay1467 : Numerics.SpanFeatureBounds (atomOwner ⟨1467,by decide⟩) (atomSpan ⟨1467,by decide⟩) (atomLeft ⟨1467,by decide⟩) (atomRight ⟨1467,by decide⟩) := by
  have hs : atomSpan ⟨1467,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1467,by decide⟩ = (⟨844039,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1467,by decide⟩ = (⟨2000857,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1467_0_0j0
  · exact n1467_0_0j1
  · exact n1467_0_0j2
  · exact n1467_0_0j3
  · exact n1467_0_0j4
  · exact n1467_0_0j5
  · exact n1467_0_0j6
  · exact n1467_0_0j7
  · exact n1467_0_0j8
  · exact n1467_0_0j9
  · exact n1467_0_0j10
private theorem n1468_0_0j0 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1468_0_0v (by simp) n1468_0_0t0
private theorem n1468_0_0j1 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1468_0_0v (by simp) n1468_0_0t1
private theorem n1468_0_0j2 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1468_0_0v (by simp) n1468_0_0t2
private theorem n1468_0_0j3 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1468_0_0v (by simp) n1468_0_0t3
private theorem n1468_0_0j5 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1468_0_0v (by simp) n1468_0_0t5
private theorem n1468_0_0j6 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1468_0_0v (fun _ => activeSpan122) n1468_0_0t6
private theorem n1468_0_0j7 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1468_0_0v (by simp) n1468_0_0t7
private theorem n1468_0_0j8 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1468_0_0v (by simp) n1468_0_0t8
private theorem n1468_0_0j9 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1468_0_0v (by simp) n1468_0_0t9
private theorem n1468_0_0j4 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1468_valid endpointValue1469_valid endpointPass1468_4
private theorem n1468_0_0j10 : SpanFeatureComponent (atomOwner ⟨1468,by decide⟩) 122 (⟨2000857,3276800,by decide,by decide⟩ : ℚ) (⟨6753493,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1468_valid endpointValue1469_valid endpointPass1468_10
theorem atomReplay1468 : Numerics.SpanFeatureBounds (atomOwner ⟨1468,by decide⟩) (atomSpan ⟨1468,by decide⟩) (atomLeft ⟨1468,by decide⟩) (atomRight ⟨1468,by decide⟩) := by
  have hs : atomSpan ⟨1468,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1468,by decide⟩ = (⟨2000857,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1468,by decide⟩ = (⟨6753493,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1468_0_0j0
  · exact n1468_0_0j1
  · exact n1468_0_0j2
  · exact n1468_0_0j3
  · exact n1468_0_0j4
  · exact n1468_0_0j5
  · exact n1468_0_0j6
  · exact n1468_0_0j7
  · exact n1468_0_0j8
  · exact n1468_0_0j9
  · exact n1468_0_0j10
private theorem n1469_0_0j0 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1469_0_0v (by simp) n1469_0_0t0
private theorem n1469_0_0j1 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1469_0_0v (by simp) n1469_0_0t1
private theorem n1469_0_0j2 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1469_0_0v (by simp) n1469_0_0t2
private theorem n1469_0_0j3 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1469_0_0v (by simp) n1469_0_0t3
private theorem n1469_0_0j5 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1469_0_0v (by simp) n1469_0_0t5
private theorem n1469_0_0j6 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1469_0_0v (fun _ => activeSpan122) n1469_0_0t6
private theorem n1469_0_0j7 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1469_0_0v (by simp) n1469_0_0t7
private theorem n1469_0_0j8 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1469_0_0v (by simp) n1469_0_0t8
private theorem n1469_0_0j9 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1469_0_0v (by simp) n1469_0_0t9
private theorem n1469_0_0j4 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1469_valid endpointValue1470_valid endpointPass1469_4
private theorem n1469_0_0j10 : SpanFeatureComponent (atomOwner ⟨1469,by decide⟩) 122 (⟨6753493,11059200,by decide,by decide⟩ : ℚ) (⟨10806581,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1469_valid endpointValue1470_valid endpointPass1469_10
theorem atomReplay1469 : Numerics.SpanFeatureBounds (atomOwner ⟨1469,by decide⟩) (atomSpan ⟨1469,by decide⟩) (atomLeft ⟨1469,by decide⟩) (atomRight ⟨1469,by decide⟩) := by
  have hs : atomSpan ⟨1469,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1469,by decide⟩ = (⟨6753493,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1469,by decide⟩ = (⟨10806581,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1469_0_0j0
  · exact n1469_0_0j1
  · exact n1469_0_0j2
  · exact n1469_0_0j3
  · exact n1469_0_0j4
  · exact n1469_0_0j5
  · exact n1469_0_0j6
  · exact n1469_0_0j7
  · exact n1469_0_0j8
  · exact n1469_0_0j9
  · exact n1469_0_0j10
private theorem n1470_0_0j0 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1470_0_0v (by simp) n1470_0_0t0
private theorem n1470_0_0j1 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1470_0_0v (by simp) n1470_0_0t1
private theorem n1470_0_0j2 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1470_0_0v (by simp) n1470_0_0t2
private theorem n1470_0_0j3 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1470_0_0v (by simp) n1470_0_0t3
private theorem n1470_0_0j5 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1470_0_0v (by simp) n1470_0_0t5
private theorem n1470_0_0j6 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1470_0_0v (fun _ => activeSpan122) n1470_0_0t6
private theorem n1470_0_0j7 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1470_0_0v (by simp) n1470_0_0t7
private theorem n1470_0_0j8 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1470_0_0v (by simp) n1470_0_0t8
private theorem n1470_0_0j9 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1470_0_0v (by simp) n1470_0_0t9
private theorem n1470_0_0j4 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1470_valid endpointValue1471_valid endpointPass1470_4
private theorem n1470_0_0j10 : SpanFeatureComponent (atomOwner ⟨1470,by decide⟩) 122 (⟨10806581,17694720,by decide,by decide⟩ : ℚ) (⟨432283537,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1470_valid endpointValue1471_valid endpointPass1470_10
theorem atomReplay1470 : Numerics.SpanFeatureBounds (atomOwner ⟨1470,by decide⟩) (atomSpan ⟨1470,by decide⟩) (atomLeft ⟨1470,by decide⟩) (atomRight ⟨1470,by decide⟩) := by
  have hs : atomSpan ⟨1470,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1470,by decide⟩ = (⟨10806581,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1470,by decide⟩ = (⟨432283537,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1470_0_0j0
  · exact n1470_0_0j1
  · exact n1470_0_0j2
  · exact n1470_0_0j3
  · exact n1470_0_0j4
  · exact n1470_0_0j5
  · exact n1470_0_0j6
  · exact n1470_0_0j7
  · exact n1470_0_0j8
  · exact n1470_0_0j9
  · exact n1470_0_0j10
private theorem n1471_0_0j0 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1471_0_0v (by simp) n1471_0_0t0
private theorem n1471_0_0j1 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1471_0_0v (by simp) n1471_0_0t1
private theorem n1471_0_0j2 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1471_0_0v (by simp) n1471_0_0t2
private theorem n1471_0_0j3 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1471_0_0v (by simp) n1471_0_0t3
private theorem n1471_0_0j5 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1471_0_0v (by simp) n1471_0_0t5
private theorem n1471_0_0j6 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1471_0_0v (fun _ => activeSpan122) n1471_0_0t6
private theorem n1471_0_0j7 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1471_0_0v (by simp) n1471_0_0t7
private theorem n1471_0_0j8 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1471_0_0v (by simp) n1471_0_0t8
private theorem n1471_0_0j9 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1471_0_0v (by simp) n1471_0_0t9
private theorem n1471_0_0j4 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1471_valid endpointValue1472_valid endpointPass1471_4
private theorem n1471_0_0j10 : SpanFeatureComponent (atomOwner ⟨1471,by decide⟩) 122 (⟨432283537,707788800,by decide,by decide⟩ : ℚ) (⟨3909,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1471_valid endpointValue1472_valid endpointPass1471_10
theorem atomReplay1471 : Numerics.SpanFeatureBounds (atomOwner ⟨1471,by decide⟩) (atomSpan ⟨1471,by decide⟩) (atomLeft ⟨1471,by decide⟩) (atomRight ⟨1471,by decide⟩) := by
  have hs : atomSpan ⟨1471,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1471,by decide⟩ = (⟨432283537,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1471,by decide⟩ = (⟨3909,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1471_0_0j0
  · exact n1471_0_0j1
  · exact n1471_0_0j2
  · exact n1471_0_0j3
  · exact n1471_0_0j4
  · exact n1471_0_0j5
  · exact n1471_0_0j6
  · exact n1471_0_0j7
  · exact n1471_0_0j8
  · exact n1471_0_0j9
  · exact n1471_0_0j10

theorem replayPart45 : CoversIndices AtomReplayed 1440 1472 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1440 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1440
  · intro h
    exact atomReplay1441
  · intro h
    exact atomReplay1442
  · intro h
    exact atomReplay1443
  · intro h
    exact atomReplay1444
  · intro h
    exact atomReplay1445
  · intro h
    exact atomReplay1446
  · intro h
    exact atomReplay1447
  · intro h
    exact atomReplay1448
  · intro h
    exact atomReplay1449
  · intro h
    exact atomReplay1450
  · intro h
    exact atomReplay1451
  · intro h
    exact atomReplay1452
  · intro h
    exact atomReplay1453
  · intro h
    exact atomReplay1454
  · intro h
    exact atomReplay1455
  · intro h
    exact atomReplay1456
  · intro h
    exact atomReplay1457
  · intro h
    exact atomReplay1458
  · intro h
    exact atomReplay1459
  · intro h
    exact atomReplay1460
  · intro h
    exact atomReplay1461
  · intro h
    exact atomReplay1462
  · intro h
    exact atomReplay1463
  · intro h
    exact atomReplay1464
  · intro h
    exact atomReplay1465
  · intro h
    exact atomReplay1466
  · intro h
    exact atomReplay1467
  · intro h
    exact atomReplay1468
  · intro h
    exact atomReplay1469
  · intro h
    exact atomReplay1470
  · intro h
    exact atomReplay1471
end Frankl.CertificateFeature
