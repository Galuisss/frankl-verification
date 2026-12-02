import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part046
import Frankl.CertificateFeatureReplay.Part044
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1472_0_0j0 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1472_0_0v (by simp) n1472_0_0t0
private theorem n1472_0_0j1 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1472_0_0v (by simp) n1472_0_0t1
private theorem n1472_0_0j2 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1472_0_0v (by simp) n1472_0_0t2
private theorem n1472_0_0j3 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1472_0_0v (by simp) n1472_0_0t3
private theorem n1472_0_0j5 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1472_0_0v (by simp) n1472_0_0t5
private theorem n1472_0_0j6 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1472_0_0v (fun _ => activeSpan122) n1472_0_0t6
private theorem n1472_0_0j7 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1472_0_0v (by simp) n1472_0_0t7
private theorem n1472_0_0j8 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1472_0_0v (by simp) n1472_0_0t8
private theorem n1472_0_0j9 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1472_0_0v (by simp) n1472_0_0t9
private theorem n1472_0_0j4 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1472_valid endpointValue1473_valid endpointPass1472_4
private theorem n1472_0_0j10 : SpanFeatureComponent (atomOwner ⟨1472,by decide⟩) 122 (⟨3909,6400,by decide,by decide⟩ : ℚ) (⟨432325007,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1472_valid endpointValue1473_valid endpointPass1472_10
theorem atomReplay1472 : Numerics.SpanFeatureBounds (atomOwner ⟨1472,by decide⟩) (atomSpan ⟨1472,by decide⟩) (atomLeft ⟨1472,by decide⟩) (atomRight ⟨1472,by decide⟩) := by
  have hs : atomSpan ⟨1472,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1472,by decide⟩ = (⟨3909,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1472,by decide⟩ = (⟨432325007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1472_0_0j0
  · exact n1472_0_0j1
  · exact n1472_0_0j2
  · exact n1472_0_0j3
  · exact n1472_0_0j4
  · exact n1472_0_0j5
  · exact n1472_0_0j6
  · exact n1472_0_0j7
  · exact n1472_0_0j8
  · exact n1472_0_0j9
  · exact n1472_0_0j10
private theorem n1473_0_0j0 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1473_0_0v (by simp) n1473_0_0t0
private theorem n1473_0_0j1 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1473_0_0v (by simp) n1473_0_0t1
private theorem n1473_0_0j2 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1473_0_0v (by simp) n1473_0_0t2
private theorem n1473_0_0j3 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1473_0_0v (by simp) n1473_0_0t3
private theorem n1473_0_0j5 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1473_0_0v (by simp) n1473_0_0t5
private theorem n1473_0_0j6 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1473_0_0v (fun _ => activeSpan122) n1473_0_0t6
private theorem n1473_0_0j7 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1473_0_0v (by simp) n1473_0_0t7
private theorem n1473_0_0j8 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1473_0_0v (by simp) n1473_0_0t8
private theorem n1473_0_0j9 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1473_0_0v (by simp) n1473_0_0t9
private theorem n1473_0_0j4 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1473_valid endpointValue1474_valid endpointPass1473_4
private theorem n1473_0_0j10 : SpanFeatureComponent (atomOwner ⟨1473,by decide⟩) 122 (⟨432325007,707788800,by decide,by decide⟩ : ℚ) (⟨54043271,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1473_valid endpointValue1474_valid endpointPass1473_10
theorem atomReplay1473 : Numerics.SpanFeatureBounds (atomOwner ⟨1473,by decide⟩) (atomSpan ⟨1473,by decide⟩) (atomLeft ⟨1473,by decide⟩) (atomRight ⟨1473,by decide⟩) := by
  have hs : atomSpan ⟨1473,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1473,by decide⟩ = (⟨432325007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1473,by decide⟩ = (⟨54043271,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1473_0_0j0
  · exact n1473_0_0j1
  · exact n1473_0_0j2
  · exact n1473_0_0j3
  · exact n1473_0_0j4
  · exact n1473_0_0j5
  · exact n1473_0_0j6
  · exact n1473_0_0j7
  · exact n1473_0_0j8
  · exact n1473_0_0j9
  · exact n1473_0_0j10
private theorem n1474_0_0j0 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1474_0_0v (by simp) n1474_0_0t0
private theorem n1474_0_0j1 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1474_0_0v (by simp) n1474_0_0t1
private theorem n1474_0_0j2 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1474_0_0v (by simp) n1474_0_0t2
private theorem n1474_0_0j3 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1474_0_0v (by simp) n1474_0_0t3
private theorem n1474_0_0j5 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1474_0_0v (by simp) n1474_0_0t5
private theorem n1474_0_0j6 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1474_0_0v (fun _ => activeSpan122) n1474_0_0t6
private theorem n1474_0_0j7 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1474_0_0v (by simp) n1474_0_0t7
private theorem n1474_0_0j8 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1474_0_0v (by simp) n1474_0_0t8
private theorem n1474_0_0j9 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1474_0_0v (by simp) n1474_0_0t9
private theorem n1474_0_0j4 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1474_valid endpointValue1475_valid endpointPass1474_4
private theorem n1474_0_0j10 : SpanFeatureComponent (atomOwner ⟨1474,by decide⟩) 122 (⟨54043271,88473600,by decide,by decide⟩ : ℚ) (⟨3202723,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1474_valid endpointValue1475_valid endpointPass1474_10
theorem atomReplay1474 : Numerics.SpanFeatureBounds (atomOwner ⟨1474,by decide⟩) (atomSpan ⟨1474,by decide⟩) (atomLeft ⟨1474,by decide⟩) (atomRight ⟨1474,by decide⟩) := by
  have hs : atomSpan ⟨1474,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1474,by decide⟩ = (⟨54043271,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1474,by decide⟩ = (⟨3202723,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1474_0_0j0
  · exact n1474_0_0j1
  · exact n1474_0_0j2
  · exact n1474_0_0j3
  · exact n1474_0_0j4
  · exact n1474_0_0j5
  · exact n1474_0_0j6
  · exact n1474_0_0j7
  · exact n1474_0_0j8
  · exact n1474_0_0j9
  · exact n1474_0_0j10
private theorem n1475_0_0j0 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1475_0_0v (by simp) n1475_0_0t0
private theorem n1475_0_0j1 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1475_0_0v (by simp) n1475_0_0t1
private theorem n1475_0_0j2 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1475_0_0v (by simp) n1475_0_0t2
private theorem n1475_0_0j3 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1475_0_0v (by simp) n1475_0_0t3
private theorem n1475_0_0j5 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1475_0_0v (by simp) n1475_0_0t5
private theorem n1475_0_0j6 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1475_0_0v (fun _ => activeSpan122) n1475_0_0t6
private theorem n1475_0_0j7 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1475_0_0v (by simp) n1475_0_0t7
private theorem n1475_0_0j8 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1475_0_0v (by simp) n1475_0_0t8
private theorem n1475_0_0j9 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1475_0_0v (by simp) n1475_0_0t9
private theorem n1475_0_0j4 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1475_valid endpointValue1476_valid endpointPass1475_4
private theorem n1475_0_0j10 : SpanFeatureComponent (atomOwner ⟨1475,by decide⟩) 122 (⟨3202723,5242880,by decide,by decide⟩ : ℚ) (⟨6756083,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1475_valid endpointValue1476_valid endpointPass1475_10
theorem atomReplay1475 : Numerics.SpanFeatureBounds (atomOwner ⟨1475,by decide⟩) (atomSpan ⟨1475,by decide⟩) (atomLeft ⟨1475,by decide⟩) (atomRight ⟨1475,by decide⟩) := by
  have hs : atomSpan ⟨1475,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1475,by decide⟩ = (⟨3202723,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1475,by decide⟩ = (⟨6756083,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1475_0_0j0
  · exact n1475_0_0j1
  · exact n1475_0_0j2
  · exact n1475_0_0j3
  · exact n1475_0_0j4
  · exact n1475_0_0j5
  · exact n1475_0_0j6
  · exact n1475_0_0j7
  · exact n1475_0_0j8
  · exact n1475_0_0j9
  · exact n1475_0_0j10
private theorem n1476_0_0j0 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1476_0_0v (by simp) n1476_0_0t0
private theorem n1476_0_0j1 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1476_0_0v (by simp) n1476_0_0t1
private theorem n1476_0_0j2 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1476_0_0v (by simp) n1476_0_0t2
private theorem n1476_0_0j3 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1476_0_0v (by simp) n1476_0_0t3
private theorem n1476_0_0j5 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1476_0_0v (by simp) n1476_0_0t5
private theorem n1476_0_0j6 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1476_0_0v (fun _ => activeSpan122) n1476_0_0t6
private theorem n1476_0_0j7 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1476_0_0v (by simp) n1476_0_0t7
private theorem n1476_0_0j8 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1476_0_0v (by simp) n1476_0_0t8
private theorem n1476_0_0j9 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1476_0_0v (by simp) n1476_0_0t9
private theorem n1476_0_0j4 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1476_valid endpointValue1477_valid endpointPass1476_4
private theorem n1476_0_0j10 : SpanFeatureComponent (atomOwner ⟨1476,by decide⟩) 122 (⟨6756083,11059200,by decide,by decide⟩ : ℚ) (⟨432411283,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1476_valid endpointValue1477_valid endpointPass1476_10
theorem atomReplay1476 : Numerics.SpanFeatureBounds (atomOwner ⟨1476,by decide⟩) (atomSpan ⟨1476,by decide⟩) (atomLeft ⟨1476,by decide⟩) (atomRight ⟨1476,by decide⟩) := by
  have hs : atomSpan ⟨1476,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1476,by decide⟩ = (⟨6756083,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1476,by decide⟩ = (⟨432411283,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1476_0_0j0
  · exact n1476_0_0j1
  · exact n1476_0_0j2
  · exact n1476_0_0j3
  · exact n1476_0_0j4
  · exact n1476_0_0j5
  · exact n1476_0_0j6
  · exact n1476_0_0j7
  · exact n1476_0_0j8
  · exact n1476_0_0j9
  · exact n1476_0_0j10
private theorem n1477_0_0j0 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1477_0_0v (by simp) n1477_0_0t0
private theorem n1477_0_0j1 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1477_0_0v (by simp) n1477_0_0t1
private theorem n1477_0_0j2 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1477_0_0v (by simp) n1477_0_0t2
private theorem n1477_0_0j3 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1477_0_0v (by simp) n1477_0_0t3
private theorem n1477_0_0j5 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1477_0_0v (by simp) n1477_0_0t5
private theorem n1477_0_0j6 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1477_0_0v (fun _ => activeSpan122) n1477_0_0t6
private theorem n1477_0_0j7 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1477_0_0v (by simp) n1477_0_0t7
private theorem n1477_0_0j8 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1477_0_0v (by simp) n1477_0_0t8
private theorem n1477_0_0j9 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1477_0_0v (by simp) n1477_0_0t9
private theorem n1477_0_0j4 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1477_valid endpointValue1478_valid endpointPass1477_4
private theorem n1477_0_0j10 : SpanFeatureComponent (atomOwner ⟨1477,by decide⟩) 122 (⟨432411283,707788800,by decide,by decide⟩ : ℚ) (⟨2002007,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1477_valid endpointValue1478_valid endpointPass1477_10
theorem atomReplay1477 : Numerics.SpanFeatureBounds (atomOwner ⟨1477,by decide⟩) (atomSpan ⟨1477,by decide⟩) (atomLeft ⟨1477,by decide⟩) (atomRight ⟨1477,by decide⟩) := by
  have hs : atomSpan ⟨1477,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1477,by decide⟩ = (⟨432411283,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1477,by decide⟩ = (⟨2002007,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1477_0_0j0
  · exact n1477_0_0j1
  · exact n1477_0_0j2
  · exact n1477_0_0j3
  · exact n1477_0_0j4
  · exact n1477_0_0j5
  · exact n1477_0_0j6
  · exact n1477_0_0j7
  · exact n1477_0_0j8
  · exact n1477_0_0j9
  · exact n1477_0_0j10
private theorem n1478_0_0j0 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1478_0_0v (by simp) n1478_0_0t0
private theorem n1478_0_0j1 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1478_0_0v (by simp) n1478_0_0t1
private theorem n1478_0_0j2 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1478_0_0v (by simp) n1478_0_0t2
private theorem n1478_0_0j3 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1478_0_0v (by simp) n1478_0_0t3
private theorem n1478_0_0j5 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1478_0_0v (by simp) n1478_0_0t5
private theorem n1478_0_0j6 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1478_0_0v (fun _ => activeSpan122) n1478_0_0t6
private theorem n1478_0_0j7 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1478_0_0v (by simp) n1478_0_0t7
private theorem n1478_0_0j8 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1478_0_0v (by simp) n1478_0_0t8
private theorem n1478_0_0j9 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1478_0_0v (by simp) n1478_0_0t9
private theorem n1478_0_0j4 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1478_valid endpointValue1479_valid endpointPass1478_4
private theorem n1478_0_0j10 : SpanFeatureComponent (atomOwner ⟨1478,by decide⟩) 122 (⟨2002007,3276800,by decide,by decide⟩ : ℚ) (⟨432455993,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1478_valid endpointValue1479_valid endpointPass1478_10
theorem atomReplay1478 : Numerics.SpanFeatureBounds (atomOwner ⟨1478,by decide⟩) (atomSpan ⟨1478,by decide⟩) (atomLeft ⟨1478,by decide⟩) (atomRight ⟨1478,by decide⟩) := by
  have hs : atomSpan ⟨1478,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1478,by decide⟩ = (⟨2002007,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1478,by decide⟩ = (⟨432455993,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1478_0_0j0
  · exact n1478_0_0j1
  · exact n1478_0_0j2
  · exact n1478_0_0j3
  · exact n1478_0_0j4
  · exact n1478_0_0j5
  · exact n1478_0_0j6
  · exact n1478_0_0j7
  · exact n1478_0_0j8
  · exact n1478_0_0j9
  · exact n1478_0_0j10
private theorem n1479_0_0j0 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1479_0_0v (by simp) n1479_0_0t0
private theorem n1479_0_0j1 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1479_0_0v (by simp) n1479_0_0t1
private theorem n1479_0_0j2 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1479_0_0v (by simp) n1479_0_0t2
private theorem n1479_0_0j3 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1479_0_0v (by simp) n1479_0_0t3
private theorem n1479_0_0j5 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1479_0_0v (by simp) n1479_0_0t5
private theorem n1479_0_0j6 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1479_0_0v (fun _ => activeSpan122) n1479_0_0t6
private theorem n1479_0_0j7 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1479_0_0v (by simp) n1479_0_0t7
private theorem n1479_0_0j8 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1479_0_0v (by simp) n1479_0_0t8
private theorem n1479_0_0j9 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1479_0_0v (by simp) n1479_0_0t9
private theorem n1479_0_0j4 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1479_valid endpointValue1480_valid endpointPass1479_4
private theorem n1479_0_0j10 : SpanFeatureComponent (atomOwner ⟨1479,by decide⟩) 122 (⟨432455993,707788800,by decide,by decide⟩ : ℚ) (⟨168937,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1479_valid endpointValue1480_valid endpointPass1479_10
theorem atomReplay1479 : Numerics.SpanFeatureBounds (atomOwner ⟨1479,by decide⟩) (atomSpan ⟨1479,by decide⟩) (atomLeft ⟨1479,by decide⟩) (atomRight ⟨1479,by decide⟩) := by
  have hs : atomSpan ⟨1479,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1479,by decide⟩ = (⟨432455993,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1479,by decide⟩ = (⟨168937,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1479_0_0j0
  · exact n1479_0_0j1
  · exact n1479_0_0j2
  · exact n1479_0_0j3
  · exact n1479_0_0j4
  · exact n1479_0_0j5
  · exact n1479_0_0j6
  · exact n1479_0_0j7
  · exact n1479_0_0j8
  · exact n1479_0_0j9
  · exact n1479_0_0j10
private theorem n1480_0_0j0 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1480_0_0v (by simp) n1480_0_0t0
private theorem n1480_0_0j1 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1480_0_0v (by simp) n1480_0_0t1
private theorem n1480_0_0j2 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1480_0_0v (by simp) n1480_0_0t2
private theorem n1480_0_0j3 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1480_0_0v (by simp) n1480_0_0t3
private theorem n1480_0_0j5 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1480_0_0v (by simp) n1480_0_0t5
private theorem n1480_0_0j6 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1480_0_0v (fun _ => activeSpan122) n1480_0_0t6
private theorem n1480_0_0j7 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1480_0_0v (by simp) n1480_0_0t7
private theorem n1480_0_0j8 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1480_0_0v (by simp) n1480_0_0t8
private theorem n1480_0_0j9 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1480_0_0v (by simp) n1480_0_0t9
private theorem n1480_0_0j4 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1480_valid endpointValue1481_valid endpointPass1480_4
private theorem n1480_0_0j10 : SpanFeatureComponent (atomOwner ⟨1480,by decide⟩) 122 (⟨168937,276480,by decide,by decide⟩ : ℚ) (⟨16018581,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1480_valid endpointValue1481_valid endpointPass1480_10
theorem atomReplay1480 : Numerics.SpanFeatureBounds (atomOwner ⟨1480,by decide⟩) (atomSpan ⟨1480,by decide⟩) (atomLeft ⟨1480,by decide⟩) (atomRight ⟨1480,by decide⟩) := by
  have hs : atomSpan ⟨1480,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1480,by decide⟩ = (⟨168937,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1480,by decide⟩ = (⟨16018581,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1480_0_0j0
  · exact n1480_0_0j1
  · exact n1480_0_0j2
  · exact n1480_0_0j3
  · exact n1480_0_0j4
  · exact n1480_0_0j5
  · exact n1480_0_0j6
  · exact n1480_0_0j7
  · exact n1480_0_0j8
  · exact n1480_0_0j9
  · exact n1480_0_0j10
private theorem n1481_0_0j0 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1481_0_0v (by simp) n1481_0_0t0
private theorem n1481_0_0j1 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1481_0_0v (by simp) n1481_0_0t1
private theorem n1481_0_0j2 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1481_0_0v (by simp) n1481_0_0t2
private theorem n1481_0_0j3 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1481_0_0v (by simp) n1481_0_0t3
private theorem n1481_0_0j5 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1481_0_0v (by simp) n1481_0_0t5
private theorem n1481_0_0j6 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1481_0_0v (fun _ => activeSpan122) n1481_0_0t6
private theorem n1481_0_0j7 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1481_0_0v (by simp) n1481_0_0t7
private theorem n1481_0_0j8 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1481_0_0v (by simp) n1481_0_0t8
private theorem n1481_0_0j9 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1481_0_0v (by simp) n1481_0_0t9
private theorem n1481_0_0j4 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1481_valid endpointValue1482_valid endpointPass1481_4
private theorem n1481_0_0j10 : SpanFeatureComponent (atomOwner ⟨1481,by decide⟩) 122 (⟨16018581,26214400,by decide,by decide⟩ : ℚ) (⟨54065611,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1481_valid endpointValue1482_valid endpointPass1481_10
theorem atomReplay1481 : Numerics.SpanFeatureBounds (atomOwner ⟨1481,by decide⟩) (atomSpan ⟨1481,by decide⟩) (atomLeft ⟨1481,by decide⟩) (atomRight ⟨1481,by decide⟩) := by
  have hs : atomSpan ⟨1481,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1481,by decide⟩ = (⟨16018581,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1481,by decide⟩ = (⟨54065611,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1481_0_0j0
  · exact n1481_0_0j1
  · exact n1481_0_0j2
  · exact n1481_0_0j3
  · exact n1481_0_0j4
  · exact n1481_0_0j5
  · exact n1481_0_0j6
  · exact n1481_0_0j7
  · exact n1481_0_0j8
  · exact n1481_0_0j9
  · exact n1481_0_0j10
private theorem n1482_0_0j0 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1482_0_0v (by simp) n1482_0_0t0
private theorem n1482_0_0j1 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1482_0_0v (by simp) n1482_0_0t1
private theorem n1482_0_0j2 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1482_0_0v (by simp) n1482_0_0t2
private theorem n1482_0_0j3 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1482_0_0v (by simp) n1482_0_0t3
private theorem n1482_0_0j5 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1482_0_0v (by simp) n1482_0_0t5
private theorem n1482_0_0j6 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1482_0_0v (fun _ => activeSpan122) n1482_0_0t6
private theorem n1482_0_0j7 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1482_0_0v (by simp) n1482_0_0t7
private theorem n1482_0_0j8 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1482_0_0v (by simp) n1482_0_0t8
private theorem n1482_0_0j9 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1482_0_0v (by simp) n1482_0_0t9
private theorem n1482_0_0j4 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1482_valid endpointValue1483_valid endpointPass1482_4
private theorem n1482_0_0j10 : SpanFeatureComponent (atomOwner ⟨1482,by decide⟩) 122 (⟨54065611,88473600,by decide,by decide⟩ : ℚ) (⟨432548317,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1482_valid endpointValue1483_valid endpointPass1482_10
theorem atomReplay1482 : Numerics.SpanFeatureBounds (atomOwner ⟨1482,by decide⟩) (atomSpan ⟨1482,by decide⟩) (atomLeft ⟨1482,by decide⟩) (atomRight ⟨1482,by decide⟩) := by
  have hs : atomSpan ⟨1482,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1482,by decide⟩ = (⟨54065611,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1482,by decide⟩ = (⟨432548317,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1482_0_0j0
  · exact n1482_0_0j1
  · exact n1482_0_0j2
  · exact n1482_0_0j3
  · exact n1482_0_0j4
  · exact n1482_0_0j5
  · exact n1482_0_0j6
  · exact n1482_0_0j7
  · exact n1482_0_0j8
  · exact n1482_0_0j9
  · exact n1482_0_0j10
private theorem n1483_0_0j0 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1483_0_0v (by simp) n1483_0_0t0
private theorem n1483_0_0j1 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1483_0_0v (by simp) n1483_0_0t1
private theorem n1483_0_0j2 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1483_0_0v (by simp) n1483_0_0t2
private theorem n1483_0_0j3 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1483_0_0v (by simp) n1483_0_0t3
private theorem n1483_0_0j5 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1483_0_0v (by simp) n1483_0_0t5
private theorem n1483_0_0j6 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1483_0_0v (fun _ => activeSpan122) n1483_0_0t6
private theorem n1483_0_0j7 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1483_0_0v (by simp) n1483_0_0t7
private theorem n1483_0_0j8 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1483_0_0v (by simp) n1483_0_0t8
private theorem n1483_0_0j9 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1483_0_0v (by simp) n1483_0_0t9
private theorem n1483_0_0j4 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1483_valid endpointValue1484_valid endpointPass1483_4
private theorem n1483_0_0j10 : SpanFeatureComponent (atomOwner ⟨1483,by decide⟩) 122 (⟨432548317,707788800,by decide,by decide⟩ : ℚ) (⟨250331,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1483_valid endpointValue1484_valid endpointPass1483_10
theorem atomReplay1483 : Numerics.SpanFeatureBounds (atomOwner ⟨1483,by decide⟩) (atomSpan ⟨1483,by decide⟩) (atomLeft ⟨1483,by decide⟩) (atomRight ⟨1483,by decide⟩) := by
  have hs : atomSpan ⟨1483,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1483,by decide⟩ = (⟨432548317,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1483,by decide⟩ = (⟨250331,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1483_0_0j0
  · exact n1483_0_0j1
  · exact n1483_0_0j2
  · exact n1483_0_0j3
  · exact n1483_0_0j4
  · exact n1483_0_0j5
  · exact n1483_0_0j6
  · exact n1483_0_0j7
  · exact n1483_0_0j8
  · exact n1483_0_0j9
  · exact n1483_0_0j10
private theorem n1484_0_0j0 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1484_0_0v (by simp) n1484_0_0t0
private theorem n1484_0_0j1 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1484_0_0v (by simp) n1484_0_0t1
private theorem n1484_0_0j2 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1484_0_0v (by simp) n1484_0_0t2
private theorem n1484_0_0j3 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1484_0_0v (by simp) n1484_0_0t3
private theorem n1484_0_0j5 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1484_0_0v (by simp) n1484_0_0t5
private theorem n1484_0_0j6 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1484_0_0v (fun _ => activeSpan122) n1484_0_0t6
private theorem n1484_0_0j7 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1484_0_0v (by simp) n1484_0_0t7
private theorem n1484_0_0j8 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1484_0_0v (by simp) n1484_0_0t8
private theorem n1484_0_0j9 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1484_0_0v (by simp) n1484_0_0t9
private theorem n1484_0_0j4 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1484_valid endpointValue1485_valid endpointPass1484_4
private theorem n1484_0_0j10 : SpanFeatureComponent (atomOwner ⟨1484,by decide⟩) 122 (⟨250331,409600,by decide,by decide⟩ : ℚ) (⟨86519167,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1484_valid endpointValue1485_valid endpointPass1484_10
theorem atomReplay1484 : Numerics.SpanFeatureBounds (atomOwner ⟨1484,by decide⟩) (atomSpan ⟨1484,by decide⟩) (atomLeft ⟨1484,by decide⟩) (atomRight ⟨1484,by decide⟩) := by
  have hs : atomSpan ⟨1484,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1484,by decide⟩ = (⟨250331,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1484,by decide⟩ = (⟨86519167,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1484_0_0j0
  · exact n1484_0_0j1
  · exact n1484_0_0j2
  · exact n1484_0_0j3
  · exact n1484_0_0j4
  · exact n1484_0_0j5
  · exact n1484_0_0j6
  · exact n1484_0_0j7
  · exact n1484_0_0j8
  · exact n1484_0_0j9
  · exact n1484_0_0j10
private theorem n1485_0_0j0 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1485_0_0v (by simp) n1485_0_0t0
private theorem n1485_0_0j1 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1485_0_0v (by simp) n1485_0_0t1
private theorem n1485_0_0j2 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1485_0_0v (by simp) n1485_0_0t2
private theorem n1485_0_0j3 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1485_0_0v (by simp) n1485_0_0t3
private theorem n1485_0_0j5 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1485_0_0v (by simp) n1485_0_0t5
private theorem n1485_0_0j6 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1485_0_0v (fun _ => activeSpan122) n1485_0_0t6
private theorem n1485_0_0j7 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1485_0_0v (by simp) n1485_0_0t7
private theorem n1485_0_0j8 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1485_0_0v (by simp) n1485_0_0t8
private theorem n1485_0_0j9 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1485_0_0v (by simp) n1485_0_0t9
private theorem n1485_0_0j4 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1485_valid endpointValue1486_valid endpointPass1485_4
private theorem n1485_0_0j10 : SpanFeatureComponent (atomOwner ⟨1485,by decide⟩) 122 (⟨86519167,141557760,by decide,by decide⟩ : ℚ) (⟨54077489,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1485_valid endpointValue1486_valid endpointPass1485_10
theorem atomReplay1485 : Numerics.SpanFeatureBounds (atomOwner ⟨1485,by decide⟩) (atomSpan ⟨1485,by decide⟩) (atomLeft ⟨1485,by decide⟩) (atomRight ⟨1485,by decide⟩) := by
  have hs : atomSpan ⟨1485,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1485,by decide⟩ = (⟨86519167,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1485,by decide⟩ = (⟨54077489,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1485_0_0j0
  · exact n1485_0_0j1
  · exact n1485_0_0j2
  · exact n1485_0_0j3
  · exact n1485_0_0j4
  · exact n1485_0_0j5
  · exact n1485_0_0j6
  · exact n1485_0_0j7
  · exact n1485_0_0j8
  · exact n1485_0_0j9
  · exact n1485_0_0j10
private theorem n1486_0_0j0 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1486_0_0v (by simp) n1486_0_0t0
private theorem n1486_0_0j1 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1486_0_0v (by simp) n1486_0_0t1
private theorem n1486_0_0j2 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1486_0_0v (by simp) n1486_0_0t2
private theorem n1486_0_0j3 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1486_0_0v (by simp) n1486_0_0t3
private theorem n1486_0_0j5 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1486_0_0v (by simp) n1486_0_0t5
private theorem n1486_0_0j6 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1486_0_0v (fun _ => activeSpan122) n1486_0_0t6
private theorem n1486_0_0j7 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1486_0_0v (by simp) n1486_0_0t7
private theorem n1486_0_0j8 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1486_0_0v (by simp) n1486_0_0t8
private theorem n1486_0_0j9 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1486_0_0v (by simp) n1486_0_0t9
private theorem n1486_0_0j4 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1486_valid endpointValue1487_valid endpointPass1486_4
private theorem n1486_0_0j10 : SpanFeatureComponent (atomOwner ⟨1486,by decide⟩) 122 (⟨54077489,88473600,by decide,by decide⟩ : ℚ) (⟨16023859,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1486_valid endpointValue1487_valid endpointPass1486_10
theorem atomReplay1486 : Numerics.SpanFeatureBounds (atomOwner ⟨1486,by decide⟩) (atomSpan ⟨1486,by decide⟩) (atomLeft ⟨1486,by decide⟩) (atomRight ⟨1486,by decide⟩) := by
  have hs : atomSpan ⟨1486,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1486,by decide⟩ = (⟨54077489,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1486,by decide⟩ = (⟨16023859,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1486_0_0j0
  · exact n1486_0_0j1
  · exact n1486_0_0j2
  · exact n1486_0_0j3
  · exact n1486_0_0j4
  · exact n1486_0_0j5
  · exact n1486_0_0j6
  · exact n1486_0_0j7
  · exact n1486_0_0j8
  · exact n1486_0_0j9
  · exact n1486_0_0j10
private theorem n1487_0_0j0 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1487_0_0v (by simp) n1487_0_0t0
private theorem n1487_0_0j1 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1487_0_0v (by simp) n1487_0_0t1
private theorem n1487_0_0j2 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1487_0_0v (by simp) n1487_0_0t2
private theorem n1487_0_0j3 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1487_0_0v (by simp) n1487_0_0t3
private theorem n1487_0_0j5 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1487_0_0v (by simp) n1487_0_0t5
private theorem n1487_0_0j6 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1487_0_0v (fun _ => activeSpan122) n1487_0_0t6
private theorem n1487_0_0j7 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1487_0_0v (by simp) n1487_0_0t7
private theorem n1487_0_0j8 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1487_0_0v (by simp) n1487_0_0t8
private theorem n1487_0_0j9 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1487_0_0v (by simp) n1487_0_0t9
private theorem n1487_0_0j4 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1487_valid endpointValue1488_valid endpointPass1487_4
private theorem n1487_0_0j10 : SpanFeatureComponent (atomOwner ⟨1487,by decide⟩) 122 (⟨16023859,26214400,by decide,by decide⟩ : ℚ) (⟨3301,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1487_valid endpointValue1488_valid endpointPass1487_10
theorem atomReplay1487 : Numerics.SpanFeatureBounds (atomOwner ⟨1487,by decide⟩) (atomSpan ⟨1487,by decide⟩) (atomLeft ⟨1487,by decide⟩) (atomRight ⟨1487,by decide⟩) := by
  have hs : atomSpan ⟨1487,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1487,by decide⟩ = (⟨16023859,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1487,by decide⟩ = (⟨3301,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1487_0_0j0
  · exact n1487_0_0j1
  · exact n1487_0_0j2
  · exact n1487_0_0j3
  · exact n1487_0_0j4
  · exact n1487_0_0j5
  · exact n1487_0_0j6
  · exact n1487_0_0j7
  · exact n1487_0_0j8
  · exact n1487_0_0j9
  · exact n1487_0_0j10
private theorem n1488_0_0j0 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1488_0_0v (by simp) n1488_0_0t0
private theorem n1488_0_0j1 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1488_0_0v (by simp) n1488_0_0t1
private theorem n1488_0_0j2 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1488_0_0v (by simp) n1488_0_0t2
private theorem n1488_0_0j3 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1488_0_0v (by simp) n1488_0_0t3
private theorem n1488_0_0j5 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1488_0_0v (by simp) n1488_0_0t5
private theorem n1488_0_0j6 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1488_0_0v (fun _ => activeSpan122) n1488_0_0t6
private theorem n1488_0_0j7 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1488_0_0v (by simp) n1488_0_0t7
private theorem n1488_0_0j8 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1488_0_0v (by simp) n1488_0_0t8
private theorem n1488_0_0j9 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1488_0_0v (by simp) n1488_0_0t9
private theorem n1488_0_0j4 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1488_valid endpointValue1489_valid endpointPass1488_4
private theorem n1488_0_0j10 : SpanFeatureComponent (atomOwner ⟨1488,by decide⟩) 122 (⟨3301,5400,by decide,by decide⟩ : ℚ) (⟨432693343,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1488_valid endpointValue1489_valid endpointPass1488_10
theorem atomReplay1488 : Numerics.SpanFeatureBounds (atomOwner ⟨1488,by decide⟩) (atomSpan ⟨1488,by decide⟩) (atomLeft ⟨1488,by decide⟩) (atomRight ⟨1488,by decide⟩) := by
  have hs : atomSpan ⟨1488,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1488,by decide⟩ = (⟨3301,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1488,by decide⟩ = (⟨432693343,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1488_0_0j0
  · exact n1488_0_0j1
  · exact n1488_0_0j2
  · exact n1488_0_0j3
  · exact n1488_0_0j4
  · exact n1488_0_0j5
  · exact n1488_0_0j6
  · exact n1488_0_0j7
  · exact n1488_0_0j8
  · exact n1488_0_0j9
  · exact n1488_0_0j10
private theorem n1489_0_0j0 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1489_0_0v (by simp) n1489_0_0t0
private theorem n1489_0_0j1 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1489_0_0v (by simp) n1489_0_0t1
private theorem n1489_0_0j2 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1489_0_0v (by simp) n1489_0_0t2
private theorem n1489_0_0j3 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1489_0_0v (by simp) n1489_0_0t3
private theorem n1489_0_0j5 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1489_0_0v (by simp) n1489_0_0t5
private theorem n1489_0_0j6 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1489_0_0v (fun _ => activeSpan122) n1489_0_0t6
private theorem n1489_0_0j7 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1489_0_0v (by simp) n1489_0_0t7
private theorem n1489_0_0j8 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1489_0_0v (by simp) n1489_0_0t8
private theorem n1489_0_0j9 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1489_0_0v (by simp) n1489_0_0t9
private theorem n1489_0_0j4 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1489_valid endpointValue1490_valid endpointPass1489_4
private theorem n1489_0_0j10 : SpanFeatureComponent (atomOwner ⟨1489,by decide⟩) 122 (⟨432693343,707788800,by decide,by decide⟩ : ℚ) (⟨80133,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1489_valid endpointValue1490_valid endpointPass1489_10
theorem atomReplay1489 : Numerics.SpanFeatureBounds (atomOwner ⟨1489,by decide⟩) (atomSpan ⟨1489,by decide⟩) (atomLeft ⟨1489,by decide⟩) (atomRight ⟨1489,by decide⟩) := by
  have hs : atomSpan ⟨1489,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1489,by decide⟩ = (⟨432693343,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1489,by decide⟩ = (⟨80133,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1489_0_0j0
  · exact n1489_0_0j1
  · exact n1489_0_0j2
  · exact n1489_0_0j3
  · exact n1489_0_0j4
  · exact n1489_0_0j5
  · exact n1489_0_0j6
  · exact n1489_0_0j7
  · exact n1489_0_0j8
  · exact n1489_0_0j9
  · exact n1489_0_0j10
private theorem n1490_0_0j0 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1490_0_0v (by simp) n1490_0_0t0
private theorem n1490_0_0j1 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1490_0_0v (by simp) n1490_0_0t1
private theorem n1490_0_0j2 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1490_0_0v (by simp) n1490_0_0t2
private theorem n1490_0_0j3 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1490_0_0v (by simp) n1490_0_0t3
private theorem n1490_0_0j5 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1490_0_0v (by simp) n1490_0_0t5
private theorem n1490_0_0j6 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1490_0_0v (fun _ => activeSpan122) n1490_0_0t6
private theorem n1490_0_0j7 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1490_0_0v (by simp) n1490_0_0t7
private theorem n1490_0_0j8 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1490_0_0v (by simp) n1490_0_0t8
private theorem n1490_0_0j9 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1490_0_0v (by simp) n1490_0_0t9
private theorem n1490_0_0j4 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1490_valid endpointValue1491_valid endpointPass1490_4
private theorem n1490_0_0j10 : SpanFeatureComponent (atomOwner ⟨1490,by decide⟩) 122 (⟨80133,131072,by decide,by decide⟩ : ℚ) (⟨432743237,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1490_valid endpointValue1491_valid endpointPass1490_10
theorem atomReplay1490 : Numerics.SpanFeatureBounds (atomOwner ⟨1490,by decide⟩) (atomSpan ⟨1490,by decide⟩) (atomLeft ⟨1490,by decide⟩) (atomRight ⟨1490,by decide⟩) := by
  have hs : atomSpan ⟨1490,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1490,by decide⟩ = (⟨80133,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1490,by decide⟩ = (⟨432743237,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1490_0_0j0
  · exact n1490_0_0j1
  · exact n1490_0_0j2
  · exact n1490_0_0j3
  · exact n1490_0_0j4
  · exact n1490_0_0j5
  · exact n1490_0_0j6
  · exact n1490_0_0j7
  · exact n1490_0_0j8
  · exact n1490_0_0j9
  · exact n1490_0_0j10
private theorem n1491_0_0j0 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1491_0_0v (by simp) n1491_0_0t0
private theorem n1491_0_0j1 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1491_0_0v (by simp) n1491_0_0t1
private theorem n1491_0_0j2 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1491_0_0v (by simp) n1491_0_0t2
private theorem n1491_0_0j3 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1491_0_0v (by simp) n1491_0_0t3
private theorem n1491_0_0j5 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1491_0_0v (by simp) n1491_0_0t5
private theorem n1491_0_0j6 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1491_0_0v (fun _ => activeSpan122) n1491_0_0t6
private theorem n1491_0_0j7 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1491_0_0v (by simp) n1491_0_0t7
private theorem n1491_0_0j8 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1491_0_0v (by simp) n1491_0_0t8
private theorem n1491_0_0j9 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1491_0_0v (by simp) n1491_0_0t9
private theorem n1491_0_0j4 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1491_valid endpointValue1492_valid endpointPass1491_4
private theorem n1491_0_0j10 : SpanFeatureComponent (atomOwner ⟨1491,by decide⟩) 122 (⟨432743237,707788800,by decide,by decide⟩ : ℚ) (⟨6762007,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1491_valid endpointValue1492_valid endpointPass1491_10
theorem atomReplay1491 : Numerics.SpanFeatureBounds (atomOwner ⟨1491,by decide⟩) (atomSpan ⟨1491,by decide⟩) (atomLeft ⟨1491,by decide⟩) (atomRight ⟨1491,by decide⟩) := by
  have hs : atomSpan ⟨1491,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1491,by decide⟩ = (⟨432743237,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1491,by decide⟩ = (⟨6762007,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1491_0_0j0
  · exact n1491_0_0j1
  · exact n1491_0_0j2
  · exact n1491_0_0j3
  · exact n1491_0_0j4
  · exact n1491_0_0j5
  · exact n1491_0_0j6
  · exact n1491_0_0j7
  · exact n1491_0_0j8
  · exact n1491_0_0j9
  · exact n1491_0_0j10
private theorem n1492_0_0j0 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1492_0_0v (by simp) n1492_0_0t0
private theorem n1492_0_0j1 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1492_0_0v (by simp) n1492_0_0t1
private theorem n1492_0_0j2 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1492_0_0v (by simp) n1492_0_0t2
private theorem n1492_0_0j3 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1492_0_0v (by simp) n1492_0_0t3
private theorem n1492_0_0j5 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1492_0_0v (by simp) n1492_0_0t5
private theorem n1492_0_0j6 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1492_0_0v (fun _ => activeSpan122) n1492_0_0t6
private theorem n1492_0_0j7 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1492_0_0v (by simp) n1492_0_0t7
private theorem n1492_0_0j8 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1492_0_0v (by simp) n1492_0_0t8
private theorem n1492_0_0j9 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1492_0_0v (by simp) n1492_0_0t9
private theorem n1492_0_0j4 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1492_valid endpointValue1493_valid endpointPass1492_4
private theorem n1492_0_0j10 : SpanFeatureComponent (atomOwner ⟨1492,by decide⟩) 122 (⟨6762007,11059200,by decide,by decide⟩ : ℚ) (⟨16029401,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1492_valid endpointValue1493_valid endpointPass1492_10
theorem atomReplay1492 : Numerics.SpanFeatureBounds (atomOwner ⟨1492,by decide⟩) (atomSpan ⟨1492,by decide⟩) (atomLeft ⟨1492,by decide⟩) (atomRight ⟨1492,by decide⟩) := by
  have hs : atomSpan ⟨1492,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1492,by decide⟩ = (⟨6762007,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1492,by decide⟩ = (⟨16029401,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1492_0_0j0
  · exact n1492_0_0j1
  · exact n1492_0_0j2
  · exact n1492_0_0j3
  · exact n1492_0_0j4
  · exact n1492_0_0j5
  · exact n1492_0_0j6
  · exact n1492_0_0j7
  · exact n1492_0_0j8
  · exact n1492_0_0j9
  · exact n1492_0_0j10
private theorem n1493_0_0j0 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1493_0_0v (by simp) n1493_0_0t0
private theorem n1493_0_0j1 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1493_0_0v (by simp) n1493_0_0t1
private theorem n1493_0_0j2 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1493_0_0v (by simp) n1493_0_0t2
private theorem n1493_0_0j3 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1493_0_0v (by simp) n1493_0_0t3
private theorem n1493_0_0j5 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1493_0_0v (by simp) n1493_0_0t5
private theorem n1493_0_0j6 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1493_0_0v (fun _ => activeSpan122) n1493_0_0t6
private theorem n1493_0_0j7 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1493_0_0v (by simp) n1493_0_0t7
private theorem n1493_0_0j8 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1493_0_0v (by simp) n1493_0_0t8
private theorem n1493_0_0j9 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1493_0_0v (by simp) n1493_0_0t9
private theorem n1493_0_0j4 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1493_valid endpointValue1494_valid endpointPass1493_4
private theorem n1493_0_0j10 : SpanFeatureComponent (atomOwner ⟨1493,by decide⟩) 122 (⟨16029401,26214400,by decide,by decide⟩ : ℚ) (⟨54102421,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1493_valid endpointValue1494_valid endpointPass1493_10
theorem atomReplay1493 : Numerics.SpanFeatureBounds (atomOwner ⟨1493,by decide⟩) (atomSpan ⟨1493,by decide⟩) (atomLeft ⟨1493,by decide⟩) (atomRight ⟨1493,by decide⟩) := by
  have hs : atomSpan ⟨1493,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1493,by decide⟩ = (⟨16029401,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1493,by decide⟩ = (⟨54102421,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1493_0_0j0
  · exact n1493_0_0j1
  · exact n1493_0_0j2
  · exact n1493_0_0j3
  · exact n1493_0_0j4
  · exact n1493_0_0j5
  · exact n1493_0_0j6
  · exact n1493_0_0j7
  · exact n1493_0_0j8
  · exact n1493_0_0j9
  · exact n1493_0_0j10
private theorem n1494_0_0j0 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1494_0_0v (by simp) n1494_0_0t0
private theorem n1494_0_0j1 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1494_0_0v (by simp) n1494_0_0t1
private theorem n1494_0_0j2 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1494_0_0v (by simp) n1494_0_0t2
private theorem n1494_0_0j3 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1494_0_0v (by simp) n1494_0_0t3
private theorem n1494_0_0j5 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1494_0_0v (by simp) n1494_0_0t5
private theorem n1494_0_0j6 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1494_0_0v (fun _ => activeSpan122) n1494_0_0t6
private theorem n1494_0_0j7 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1494_0_0v (by simp) n1494_0_0t7
private theorem n1494_0_0j8 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1494_0_0v (by simp) n1494_0_0t8
private theorem n1494_0_0j9 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1494_0_0v (by simp) n1494_0_0t9
private theorem n1494_0_0j4 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1494_valid endpointValue1495_valid endpointPass1494_4
private theorem n1494_0_0j10 : SpanFeatureComponent (atomOwner ⟨1494,by decide⟩) 122 (⟨54102421,88473600,by decide,by decide⟩ : ℚ) (⟨86569013,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1494_valid endpointValue1495_valid endpointPass1494_10
theorem atomReplay1494 : Numerics.SpanFeatureBounds (atomOwner ⟨1494,by decide⟩) (atomSpan ⟨1494,by decide⟩) (atomLeft ⟨1494,by decide⟩) (atomRight ⟨1494,by decide⟩) := by
  have hs : atomSpan ⟨1494,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1494,by decide⟩ = (⟨54102421,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1494,by decide⟩ = (⟨86569013,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1494_0_0j0
  · exact n1494_0_0j1
  · exact n1494_0_0j2
  · exact n1494_0_0j3
  · exact n1494_0_0j4
  · exact n1494_0_0j5
  · exact n1494_0_0j6
  · exact n1494_0_0j7
  · exact n1494_0_0j8
  · exact n1494_0_0j9
  · exact n1494_0_0j10
private theorem n1495_0_0j0 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1495_0_0v (by simp) n1495_0_0t0
private theorem n1495_0_0j1 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1495_0_0v (by simp) n1495_0_0t1
private theorem n1495_0_0j2 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1495_0_0v (by simp) n1495_0_0t2
private theorem n1495_0_0j3 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1495_0_0v (by simp) n1495_0_0t3
private theorem n1495_0_0j5 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1495_0_0v (by simp) n1495_0_0t5
private theorem n1495_0_0j6 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1495_0_0v (fun _ => activeSpan122) n1495_0_0t6
private theorem n1495_0_0j7 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1495_0_0v (by simp) n1495_0_0t7
private theorem n1495_0_0j8 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1495_0_0v (by simp) n1495_0_0t8
private theorem n1495_0_0j9 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1495_0_0v (by simp) n1495_0_0t9
private theorem n1495_0_0j4 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1495_valid endpointValue1496_valid endpointPass1495_4
private theorem n1495_0_0j10 : SpanFeatureComponent (atomOwner ⟨1495,by decide⟩) 122 (⟨86569013,141557760,by decide,by decide⟩ : ℚ) (⟨31313,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1495_valid endpointValue1496_valid endpointPass1495_10
theorem atomReplay1495 : Numerics.SpanFeatureBounds (atomOwner ⟨1495,by decide⟩) (atomSpan ⟨1495,by decide⟩) (atomLeft ⟨1495,by decide⟩) (atomRight ⟨1495,by decide⟩) := by
  have hs : atomSpan ⟨1495,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1495,by decide⟩ = (⟨86569013,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1495,by decide⟩ = (⟨31313,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1495_0_0j0
  · exact n1495_0_0j1
  · exact n1495_0_0j2
  · exact n1495_0_0j3
  · exact n1495_0_0j4
  · exact n1495_0_0j5
  · exact n1495_0_0j6
  · exact n1495_0_0j7
  · exact n1495_0_0j8
  · exact n1495_0_0j9
  · exact n1495_0_0j10
private theorem n1496_0_0j0 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1496_0_0v (by simp) n1496_0_0t0
private theorem n1496_0_0j1 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1496_0_0v (by simp) n1496_0_0t1
private theorem n1496_0_0j2 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1496_0_0v (by simp) n1496_0_0t2
private theorem n1496_0_0j3 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1496_0_0v (by simp) n1496_0_0t3
private theorem n1496_0_0j5 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1496_0_0v (by simp) n1496_0_0t5
private theorem n1496_0_0j6 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1496_0_0v (fun _ => activeSpan122) n1496_0_0t6
private theorem n1496_0_0j7 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1496_0_0v (by simp) n1496_0_0t7
private theorem n1496_0_0j8 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1496_0_0v (by simp) n1496_0_0t8
private theorem n1496_0_0j9 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1496_0_0v (by simp) n1496_0_0t9
private theorem n1496_0_0j4 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1496_valid endpointValue1497_valid endpointPass1496_4
private theorem n1496_0_0j10 : SpanFeatureComponent (atomOwner ⟨1496,by decide⟩) 122 (⟨31313,51200,by decide,by decide⟩ : ℚ) (⟨432896903,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1496_valid endpointValue1497_valid endpointPass1496_10
theorem atomReplay1496 : Numerics.SpanFeatureBounds (atomOwner ⟨1496,by decide⟩) (atomSpan ⟨1496,by decide⟩) (atomLeft ⟨1496,by decide⟩) (atomRight ⟨1496,by decide⟩) := by
  have hs : atomSpan ⟨1496,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1496,by decide⟩ = (⟨31313,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1496,by decide⟩ = (⟨432896903,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1496_0_0j0
  · exact n1496_0_0j1
  · exact n1496_0_0j2
  · exact n1496_0_0j3
  · exact n1496_0_0j4
  · exact n1496_0_0j5
  · exact n1496_0_0j6
  · exact n1496_0_0j7
  · exact n1496_0_0j8
  · exact n1496_0_0j9
  · exact n1496_0_0j10
private theorem n1497_0_0j0 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1497_0_0v (by simp) n1497_0_0t0
private theorem n1497_0_0j1 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1497_0_0v (by simp) n1497_0_0t1
private theorem n1497_0_0j2 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1497_0_0v (by simp) n1497_0_0t2
private theorem n1497_0_0j3 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1497_0_0v (by simp) n1497_0_0t3
private theorem n1497_0_0j5 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1497_0_0v (by simp) n1497_0_0t5
private theorem n1497_0_0j6 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1497_0_0v (fun _ => activeSpan122) n1497_0_0t6
private theorem n1497_0_0j7 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1497_0_0v (by simp) n1497_0_0t7
private theorem n1497_0_0j8 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1497_0_0v (by simp) n1497_0_0t8
private theorem n1497_0_0j9 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1497_0_0v (by simp) n1497_0_0t9
private theorem n1497_0_0j4 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1497_valid endpointValue1498_valid endpointPass1497_4
private theorem n1497_0_0j10 : SpanFeatureComponent (atomOwner ⟨1497,by decide⟩) 122 (⟨432896903,707788800,by decide,by decide⟩ : ℚ) (⟨54115379,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1497_valid endpointValue1498_valid endpointPass1497_10
theorem atomReplay1497 : Numerics.SpanFeatureBounds (atomOwner ⟨1497,by decide⟩) (atomSpan ⟨1497,by decide⟩) (atomLeft ⟨1497,by decide⟩) (atomRight ⟨1497,by decide⟩) := by
  have hs : atomSpan ⟨1497,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1497,by decide⟩ = (⟨432896903,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1497,by decide⟩ = (⟨54115379,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1497_0_0j0
  · exact n1497_0_0j1
  · exact n1497_0_0j2
  · exact n1497_0_0j3
  · exact n1497_0_0j4
  · exact n1497_0_0j5
  · exact n1497_0_0j6
  · exact n1497_0_0j7
  · exact n1497_0_0j8
  · exact n1497_0_0j9
  · exact n1497_0_0j10
private theorem n1498_0_0j0 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1498_0_0v (by simp) n1498_0_0t0
private theorem n1498_0_0j1 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1498_0_0v (by simp) n1498_0_0t1
private theorem n1498_0_0j2 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1498_0_0v (by simp) n1498_0_0t2
private theorem n1498_0_0j3 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1498_0_0v (by simp) n1498_0_0t3
private theorem n1498_0_0j5 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1498_0_0v (by simp) n1498_0_0t5
private theorem n1498_0_0j6 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1498_0_0v (fun _ => activeSpan122) n1498_0_0t6
private theorem n1498_0_0j7 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1498_0_0v (by simp) n1498_0_0t7
private theorem n1498_0_0j8 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1498_0_0v (by simp) n1498_0_0t8
private theorem n1498_0_0j9 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1498_0_0v (by simp) n1498_0_0t9
private theorem n1498_0_0j4 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1498_valid endpointValue1499_valid endpointPass1498_4
private theorem n1498_0_0j10 : SpanFeatureComponent (atomOwner ⟨1498,by decide⟩) 122 (⟨54115379,88473600,by decide,by decide⟩ : ℚ) (⟨16035159,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1498_valid endpointValue1499_valid endpointPass1498_10
theorem atomReplay1498 : Numerics.SpanFeatureBounds (atomOwner ⟨1498,by decide⟩) (atomSpan ⟨1498,by decide⟩) (atomLeft ⟨1498,by decide⟩) (atomRight ⟨1498,by decide⟩) := by
  have hs : atomSpan ⟨1498,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1498,by decide⟩ = (⟨54115379,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1498,by decide⟩ = (⟨16035159,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1498_0_0j0
  · exact n1498_0_0j1
  · exact n1498_0_0j2
  · exact n1498_0_0j3
  · exact n1498_0_0j4
  · exact n1498_0_0j5
  · exact n1498_0_0j6
  · exact n1498_0_0j7
  · exact n1498_0_0j8
  · exact n1498_0_0j9
  · exact n1498_0_0j10
private theorem n1499_0_0j0 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1499_0_0v (by simp) n1499_0_0t0
private theorem n1499_0_0j1 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1499_0_0v (by simp) n1499_0_0t1
private theorem n1499_0_0j2 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1499_0_0v (by simp) n1499_0_0t2
private theorem n1499_0_0j3 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1499_0_0v (by simp) n1499_0_0t3
private theorem n1499_0_0j5 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1499_0_0v (by simp) n1499_0_0t5
private theorem n1499_0_0j6 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1499_0_0v (fun _ => activeSpan122) n1499_0_0t6
private theorem n1499_0_0j7 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1499_0_0v (by simp) n1499_0_0t7
private theorem n1499_0_0j8 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1499_0_0v (by simp) n1499_0_0t8
private theorem n1499_0_0j9 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1499_0_0v (by simp) n1499_0_0t9
private theorem n1499_0_0j4 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1499_valid endpointValue1500_valid endpointPass1499_4
private theorem n1499_0_0j10 : SpanFeatureComponent (atomOwner ⟨1499,by decide⟩) 122 (⟨16035159,26214400,by decide,by decide⟩ : ℚ) (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1499_valid endpointValue1500_valid endpointPass1499_10
theorem atomReplay1499 : Numerics.SpanFeatureBounds (atomOwner ⟨1499,by decide⟩) (atomSpan ⟨1499,by decide⟩) (atomLeft ⟨1499,by decide⟩) (atomRight ⟨1499,by decide⟩) := by
  have hs : atomSpan ⟨1499,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1499,by decide⟩ = (⟨16035159,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1499,by decide⟩ = (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1499_0_0j0
  · exact n1499_0_0j1
  · exact n1499_0_0j2
  · exact n1499_0_0j3
  · exact n1499_0_0j4
  · exact n1499_0_0j5
  · exact n1499_0_0j6
  · exact n1499_0_0j7
  · exact n1499_0_0j8
  · exact n1499_0_0j9
  · exact n1499_0_0j10
private theorem n1500_0_0j0 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1500_0_0v (by simp) n1500_0_0t0
private theorem n1500_0_0j1 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1500_0_0v (by simp) n1500_0_0t1
private theorem n1500_0_0j2 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1500_0_0v (by simp) n1500_0_0t2
private theorem n1500_0_0j3 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1500_0_0v (by simp) n1500_0_0t3
private theorem n1500_0_0j5 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1500_0_0v (by simp) n1500_0_0t5
private theorem n1500_0_0j6 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1500_0_0v (fun _ => activeSpan122) n1500_0_0t6
private theorem n1500_0_0j7 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1500_0_0v (by simp) n1500_0_0t7
private theorem n1500_0_0j8 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1500_0_0v (by simp) n1500_0_0t8
private theorem n1500_0_0j9 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1500_0_0v (by simp) n1500_0_0t9
private theorem n1500_0_0j4 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1500_valid endpointValue1501_valid endpointPass1500_4
private theorem n1500_0_0j10 : SpanFeatureComponent (atomOwner ⟨1500,by decide⟩) 122 (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) (⟨1353049,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1500_valid endpointValue1501_valid endpointPass1500_10
theorem atomReplay1500 : Numerics.SpanFeatureBounds (atomOwner ⟨1500,by decide⟩) (atomSpan ⟨1500,by decide⟩) (atomLeft ⟨1500,by decide⟩) (atomRight ⟨1500,by decide⟩) := by
  have hs : atomSpan ⟨1500,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1500,by decide⟩ = (⟨3463699769,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1500,by decide⟩ = (⟨1353049,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1500_0_0j0
  · exact n1500_0_0j1
  · exact n1500_0_0j2
  · exact n1500_0_0j3
  · exact n1500_0_0j4
  · exact n1500_0_0j5
  · exact n1500_0_0j6
  · exact n1500_0_0j7
  · exact n1500_0_0j8
  · exact n1500_0_0j9
  · exact n1500_0_0j10
private theorem n1501_0_0j0 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1501_0_0v (by simp) n1501_0_0t0
private theorem n1501_0_0j1 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1501_0_0v (by simp) n1501_0_0t1
private theorem n1501_0_0j2 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1501_0_0v (by simp) n1501_0_0t2
private theorem n1501_0_0j3 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1501_0_0v (by simp) n1501_0_0t3
private theorem n1501_0_0j5 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1501_0_0v (by simp) n1501_0_0t5
private theorem n1501_0_0j6 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1501_0_0v (fun _ => activeSpan122) n1501_0_0t6
private theorem n1501_0_0j7 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1501_0_0v (by simp) n1501_0_0t7
private theorem n1501_0_0j8 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1501_0_0v (by simp) n1501_0_0t8
private theorem n1501_0_0j9 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1501_0_0v (by simp) n1501_0_0t9
private theorem n1501_0_0j4 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1501_valid endpointValue1502_valid endpointPass1501_4
private theorem n1501_0_0j10 : SpanFeatureComponent (atomOwner ⟨1501,by decide⟩) 122 (⟨1353049,2211840,by decide,by decide⟩ : ℚ) (⟨128293013,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1501_valid endpointValue1502_valid endpointPass1501_10
theorem atomReplay1501 : Numerics.SpanFeatureBounds (atomOwner ⟨1501,by decide⟩) (atomSpan ⟨1501,by decide⟩) (atomLeft ⟨1501,by decide⟩) (atomRight ⟨1501,by decide⟩) := by
  have hs : atomSpan ⟨1501,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1501,by decide⟩ = (⟨1353049,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1501,by decide⟩ = (⟨128293013,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1501_0_0j0
  · exact n1501_0_0j1
  · exact n1501_0_0j2
  · exact n1501_0_0j3
  · exact n1501_0_0j4
  · exact n1501_0_0j5
  · exact n1501_0_0j6
  · exact n1501_0_0j7
  · exact n1501_0_0j8
  · exact n1501_0_0j9
  · exact n1501_0_0j10
private theorem n1502_0_0j0 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1502_0_0v (by simp) n1502_0_0t0
private theorem n1502_0_0j1 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1502_0_0v (by simp) n1502_0_0t1
private theorem n1502_0_0j2 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1502_0_0v (by simp) n1502_0_0t2
private theorem n1502_0_0j3 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1502_0_0v (by simp) n1502_0_0t3
private theorem n1502_0_0j5 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1502_0_0v (by simp) n1502_0_0t5
private theorem n1502_0_0j6 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1502_0_0v (fun _ => activeSpan122) n1502_0_0t6
private theorem n1502_0_0j7 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1502_0_0v (by simp) n1502_0_0t7
private theorem n1502_0_0j8 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1502_0_0v (by simp) n1502_0_0t8
private theorem n1502_0_0j9 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1502_0_0v (by simp) n1502_0_0t9
private theorem n1502_0_0j4 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1502_valid endpointValue1503_valid endpointPass1502_4
private theorem n1502_0_0j10 : SpanFeatureComponent (atomOwner ⟨1502,by decide⟩) 122 (⟨128293013,209715200,by decide,by decide⟩ : ℚ) (⟨433002187,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1502_valid endpointValue1503_valid endpointPass1502_10
theorem atomReplay1502 : Numerics.SpanFeatureBounds (atomOwner ⟨1502,by decide⟩) (atomSpan ⟨1502,by decide⟩) (atomLeft ⟨1502,by decide⟩) (atomRight ⟨1502,by decide⟩) := by
  have hs : atomSpan ⟨1502,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1502,by decide⟩ = (⟨128293013,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1502,by decide⟩ = (⟨433002187,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1502_0_0j0
  · exact n1502_0_0j1
  · exact n1502_0_0j2
  · exact n1502_0_0j3
  · exact n1502_0_0j4
  · exact n1502_0_0j5
  · exact n1502_0_0j6
  · exact n1502_0_0j7
  · exact n1502_0_0j8
  · exact n1502_0_0j9
  · exact n1502_0_0j10
private theorem n1503_0_0j0 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1503_0_0v (by simp) n1503_0_0t0
private theorem n1503_0_0j1 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1503_0_0v (by simp) n1503_0_0t1
private theorem n1503_0_0j2 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1503_0_0v (by simp) n1503_0_0t2
private theorem n1503_0_0j3 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1503_0_0v (by simp) n1503_0_0t3
private theorem n1503_0_0j5 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1503_0_0v (by simp) n1503_0_0t5
private theorem n1503_0_0j6 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1503_0_0v (fun _ => activeSpan122) n1503_0_0t6
private theorem n1503_0_0j7 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1503_0_0v (by simp) n1503_0_0t7
private theorem n1503_0_0j8 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1503_0_0v (by simp) n1503_0_0t8
private theorem n1503_0_0j9 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1503_0_0v (by simp) n1503_0_0t9
private theorem n1503_0_0j4 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1503_valid endpointValue1504_valid endpointPass1503_4
private theorem n1503_0_0j10 : SpanFeatureComponent (atomOwner ⟨1503,by decide⟩) 122 (⟨433002187,707788800,by decide,by decide⟩ : ℚ) (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1503_valid endpointValue1504_valid endpointPass1503_10
theorem atomReplay1503 : Numerics.SpanFeatureBounds (atomOwner ⟨1503,by decide⟩) (atomSpan ⟨1503,by decide⟩) (atomLeft ⟨1503,by decide⟩) (atomRight ⟨1503,by decide⟩) := by
  have hs : atomSpan ⟨1503,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1503,by decide⟩ = (⟨433002187,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1503,by decide⟩ = (⟨3464123869,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1503_0_0j0
  · exact n1503_0_0j1
  · exact n1503_0_0j2
  · exact n1503_0_0j3
  · exact n1503_0_0j4
  · exact n1503_0_0j5
  · exact n1503_0_0j6
  · exact n1503_0_0j7
  · exact n1503_0_0j8
  · exact n1503_0_0j9
  · exact n1503_0_0j10

theorem replayPart46 : CoversIndices AtomReplayed 1472 1504 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1472 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1472
  · intro h
    exact atomReplay1473
  · intro h
    exact atomReplay1474
  · intro h
    exact atomReplay1475
  · intro h
    exact atomReplay1476
  · intro h
    exact atomReplay1477
  · intro h
    exact atomReplay1478
  · intro h
    exact atomReplay1479
  · intro h
    exact atomReplay1480
  · intro h
    exact atomReplay1481
  · intro h
    exact atomReplay1482
  · intro h
    exact atomReplay1483
  · intro h
    exact atomReplay1484
  · intro h
    exact atomReplay1485
  · intro h
    exact atomReplay1486
  · intro h
    exact atomReplay1487
  · intro h
    exact atomReplay1488
  · intro h
    exact atomReplay1489
  · intro h
    exact atomReplay1490
  · intro h
    exact atomReplay1491
  · intro h
    exact atomReplay1492
  · intro h
    exact atomReplay1493
  · intro h
    exact atomReplay1494
  · intro h
    exact atomReplay1495
  · intro h
    exact atomReplay1496
  · intro h
    exact atomReplay1497
  · intro h
    exact atomReplay1498
  · intro h
    exact atomReplay1499
  · intro h
    exact atomReplay1500
  · intro h
    exact atomReplay1501
  · intro h
    exact atomReplay1502
  · intro h
    exact atomReplay1503
end Frankl.CertificateFeature
