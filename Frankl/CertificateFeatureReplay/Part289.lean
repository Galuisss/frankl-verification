import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part289
import Frankl.CertificateFeatureReplay.Part287
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9248_0_0j0 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9248_0_0v (by simp) n9248_0_0t0
private theorem n9248_0_0j1 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9248_0_0v (by simp) n9248_0_0t1
private theorem n9248_0_0j2 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9248_0_0v (by simp) n9248_0_0t2
private theorem n9248_0_0j3 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9248_0_0v (by simp) n9248_0_0t3
private theorem n9248_0_0j5 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9248_0_0v (by simp) n9248_0_0t5
private theorem n9248_0_0j6 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9248_0_0v (fun _ => activeSpan135) n9248_0_0t6
private theorem n9248_0_0j7 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9248_0_0v (by simp) n9248_0_0t7
private theorem n9248_0_0j8 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9248_0_0v (by simp) n9248_0_0t8
private theorem n9248_0_0j9 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9248_0_0v (by simp) n9248_0_0t9
private theorem n9248_0_0j4 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9248_valid endpointValue9249_valid endpointPass9248_4
private theorem n9248_0_0j10 : SpanFeatureComponent (atomOwner ⟨9248,by decide⟩) 135 (⟨11963279,17694720,by decide,by decide⟩ : ℚ) (⟨141790473,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9248_valid endpointValue9249_valid endpointPass9248_10
theorem atomReplay9248 : Numerics.SpanFeatureBounds (atomOwner ⟨9248,by decide⟩) (atomSpan ⟨9248,by decide⟩) (atomLeft ⟨9248,by decide⟩) (atomRight ⟨9248,by decide⟩) := by
  have hs : atomSpan ⟨9248,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9248,by decide⟩ = (⟨11963279,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9248,by decide⟩ = (⟨141790473,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9248_0_0j0
  · exact n9248_0_0j1
  · exact n9248_0_0j2
  · exact n9248_0_0j3
  · exact n9248_0_0j4
  · exact n9248_0_0j5
  · exact n9248_0_0j6
  · exact n9248_0_0j7
  · exact n9248_0_0j8
  · exact n9248_0_0j9
  · exact n9248_0_0j10
private theorem n9249_0_0j0 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9249_0_0v (by simp) n9249_0_0t0
private theorem n9249_0_0j1 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9249_0_0v (by simp) n9249_0_0t1
private theorem n9249_0_0j2 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9249_0_0v (by simp) n9249_0_0t2
private theorem n9249_0_0j3 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9249_0_0v (by simp) n9249_0_0t3
private theorem n9249_0_0j5 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9249_0_0v (by simp) n9249_0_0t5
private theorem n9249_0_0j6 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9249_0_0v (fun _ => activeSpan135) n9249_0_0t6
private theorem n9249_0_0j7 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9249_0_0v (by simp) n9249_0_0t7
private theorem n9249_0_0j8 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9249_0_0v (by simp) n9249_0_0t8
private theorem n9249_0_0j9 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9249_0_0v (by simp) n9249_0_0t9
private theorem n9249_0_0j4 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9249_valid endpointValue9250_valid endpointPass9249_4
private theorem n9249_0_0j10 : SpanFeatureComponent (atomOwner ⟨9249,by decide⟩) 135 (⟨141790473,209715200,by decide,by decide⟩ : ℚ) (⟨478554589,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9249_valid endpointValue9250_valid endpointPass9249_10
theorem atomReplay9249 : Numerics.SpanFeatureBounds (atomOwner ⟨9249,by decide⟩) (atomSpan ⟨9249,by decide⟩) (atomLeft ⟨9249,by decide⟩) (atomRight ⟨9249,by decide⟩) := by
  have hs : atomSpan ⟨9249,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9249,by decide⟩ = (⟨141790473,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9249,by decide⟩ = (⟨478554589,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9249_0_0j0
  · exact n9249_0_0j1
  · exact n9249_0_0j2
  · exact n9249_0_0j3
  · exact n9249_0_0j4
  · exact n9249_0_0j5
  · exact n9249_0_0j6
  · exact n9249_0_0j7
  · exact n9249_0_0j8
  · exact n9249_0_0j9
  · exact n9249_0_0j10
private theorem n9250_0_0j0 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9250_0_0v (by simp) n9250_0_0t0
private theorem n9250_0_0j1 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9250_0_0v (by simp) n9250_0_0t1
private theorem n9250_0_0j2 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9250_0_0v (by simp) n9250_0_0t2
private theorem n9250_0_0j3 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9250_0_0v (by simp) n9250_0_0t3
private theorem n9250_0_0j5 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9250_0_0v (by simp) n9250_0_0t5
private theorem n9250_0_0j6 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9250_0_0v (fun _ => activeSpan135) n9250_0_0t6
private theorem n9250_0_0j7 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9250_0_0v (by simp) n9250_0_0t7
private theorem n9250_0_0j8 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9250_0_0v (by simp) n9250_0_0t8
private theorem n9250_0_0j9 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9250_0_0v (by simp) n9250_0_0t9
private theorem n9250_0_0j4 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9250_valid endpointValue9251_valid endpointPass9250_4
private theorem n9250_0_0j10 : SpanFeatureComponent (atomOwner ⟨9250,by decide⟩) 135 (⟨478554589,707788800,by decide,by decide⟩ : ℚ) (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9250_valid endpointValue9251_valid endpointPass9250_10
theorem atomReplay9250 : Numerics.SpanFeatureBounds (atomOwner ⟨9250,by decide⟩) (atomSpan ⟨9250,by decide⟩) (atomLeft ⟨9250,by decide⟩) (atomRight ⟨9250,by decide⟩) := by
  have hs : atomSpan ⟨9250,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9250,by decide⟩ = (⟨478554589,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9250,by decide⟩ = (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9250_0_0j0
  · exact n9250_0_0j1
  · exact n9250_0_0j2
  · exact n9250_0_0j3
  · exact n9250_0_0j4
  · exact n9250_0_0j5
  · exact n9250_0_0j6
  · exact n9250_0_0j7
  · exact n9250_0_0j8
  · exact n9250_0_0j9
  · exact n9250_0_0j10
private theorem n9251_0_0j0 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9251_0_0v (by simp) n9251_0_0t0
private theorem n9251_0_0j1 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9251_0_0v (by simp) n9251_0_0t1
private theorem n9251_0_0j2 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9251_0_0v (by simp) n9251_0_0t2
private theorem n9251_0_0j3 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9251_0_0v (by simp) n9251_0_0t3
private theorem n9251_0_0j5 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9251_0_0v (by simp) n9251_0_0t5
private theorem n9251_0_0j6 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9251_0_0v (fun _ => activeSpan135) n9251_0_0t6
private theorem n9251_0_0j7 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9251_0_0v (by simp) n9251_0_0t7
private theorem n9251_0_0j8 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9251_0_0v (by simp) n9251_0_0t8
private theorem n9251_0_0j9 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9251_0_0v (by simp) n9251_0_0t9
private theorem n9251_0_0j4 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9251_valid endpointValue9252_valid endpointPass9251_4
private theorem n9251_0_0j10 : SpanFeatureComponent (atomOwner ⟨9251,by decide⟩) 135 (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) (⟨55391,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9251_valid endpointValue9252_valid endpointPass9251_10
theorem atomReplay9251 : Numerics.SpanFeatureBounds (atomOwner ⟨9251,by decide⟩) (atomSpan ⟨9251,by decide⟩) (atomLeft ⟨9251,by decide⟩) (atomRight ⟨9251,by decide⟩) := by
  have hs : atomSpan ⟨9251,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9251,by decide⟩ = (⟨3828531097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9251,by decide⟩ = (⟨55391,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9251_0_0j0
  · exact n9251_0_0j1
  · exact n9251_0_0j2
  · exact n9251_0_0j3
  · exact n9251_0_0j4
  · exact n9251_0_0j5
  · exact n9251_0_0j6
  · exact n9251_0_0j7
  · exact n9251_0_0j8
  · exact n9251_0_0j9
  · exact n9251_0_0j10
private theorem n9252_0_0j0 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9252_0_0v (by simp) n9252_0_0t0
private theorem n9252_0_0j1 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9252_0_0v (by simp) n9252_0_0t1
private theorem n9252_0_0j2 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9252_0_0v (by simp) n9252_0_0t2
private theorem n9252_0_0j3 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9252_0_0v (by simp) n9252_0_0t3
private theorem n9252_0_0j5 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9252_0_0v (by simp) n9252_0_0t5
private theorem n9252_0_0j6 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9252_0_0v (fun _ => activeSpan135) n9252_0_0t6
private theorem n9252_0_0j7 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9252_0_0v (by simp) n9252_0_0t7
private theorem n9252_0_0j8 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9252_0_0v (by simp) n9252_0_0t8
private theorem n9252_0_0j9 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9252_0_0v (by simp) n9252_0_0t9
private theorem n9252_0_0j4 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9252_valid endpointValue9253_valid endpointPass9252_4
private theorem n9252_0_0j10 : SpanFeatureComponent (atomOwner ⟨9252,by decide⟩) 135 (⟨55391,81920,by decide,by decide⟩ : ℚ) (⟨153148847,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9252_valid endpointValue9253_valid endpointPass9252_10
theorem atomReplay9252 : Numerics.SpanFeatureBounds (atomOwner ⟨9252,by decide⟩) (atomSpan ⟨9252,by decide⟩) (atomLeft ⟨9252,by decide⟩) (atomRight ⟨9252,by decide⟩) := by
  have hs : atomSpan ⟨9252,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9252,by decide⟩ = (⟨55391,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9252,by decide⟩ = (⟨153148847,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9252_0_0j0
  · exact n9252_0_0j1
  · exact n9252_0_0j2
  · exact n9252_0_0j3
  · exact n9252_0_0j4
  · exact n9252_0_0j5
  · exact n9252_0_0j6
  · exact n9252_0_0j7
  · exact n9252_0_0j8
  · exact n9252_0_0j9
  · exact n9252_0_0j10
private theorem n9253_0_0j0 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9253_0_0v (by simp) n9253_0_0t0
private theorem n9253_0_0j1 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9253_0_0v (by simp) n9253_0_0t1
private theorem n9253_0_0j2 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9253_0_0v (by simp) n9253_0_0t2
private theorem n9253_0_0j3 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9253_0_0v (by simp) n9253_0_0t3
private theorem n9253_0_0j5 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9253_0_0v (by simp) n9253_0_0t5
private theorem n9253_0_0j6 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9253_0_0v (fun _ => activeSpan135) n9253_0_0t6
private theorem n9253_0_0j7 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9253_0_0v (by simp) n9253_0_0t7
private theorem n9253_0_0j8 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9253_0_0v (by simp) n9253_0_0t8
private theorem n9253_0_0j9 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9253_0_0v (by simp) n9253_0_0t9
private theorem n9253_0_0j4 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9253_valid endpointValue9254_valid endpointPass9253_4
private theorem n9253_0_0j10 : SpanFeatureComponent (atomOwner ⟨9253,by decide⟩) 135 (⟨153148847,226492416,by decide,by decide⟩ : ℚ) (⟨478602107,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9253_valid endpointValue9254_valid endpointPass9253_10
theorem atomReplay9253 : Numerics.SpanFeatureBounds (atomOwner ⟨9253,by decide⟩) (atomSpan ⟨9253,by decide⟩) (atomLeft ⟨9253,by decide⟩) (atomRight ⟨9253,by decide⟩) := by
  have hs : atomSpan ⟨9253,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9253,by decide⟩ = (⟨153148847,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9253,by decide⟩ = (⟨478602107,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9253_0_0j0
  · exact n9253_0_0j1
  · exact n9253_0_0j2
  · exact n9253_0_0j3
  · exact n9253_0_0j4
  · exact n9253_0_0j5
  · exact n9253_0_0j6
  · exact n9253_0_0j7
  · exact n9253_0_0j8
  · exact n9253_0_0j9
  · exact n9253_0_0j10
private theorem n9254_0_0j0 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9254_0_0v (by simp) n9254_0_0t0
private theorem n9254_0_0j1 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9254_0_0v (by simp) n9254_0_0t1
private theorem n9254_0_0j2 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9254_0_0v (by simp) n9254_0_0t2
private theorem n9254_0_0j3 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9254_0_0v (by simp) n9254_0_0t3
private theorem n9254_0_0j5 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9254_0_0v (by simp) n9254_0_0t5
private theorem n9254_0_0j6 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9254_0_0v (fun _ => activeSpan135) n9254_0_0t6
private theorem n9254_0_0j7 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9254_0_0v (by simp) n9254_0_0t7
private theorem n9254_0_0j8 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9254_0_0v (by simp) n9254_0_0t8
private theorem n9254_0_0j9 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9254_0_0v (by simp) n9254_0_0t9
private theorem n9254_0_0j4 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9254_valid endpointValue9255_valid endpointPass9254_4
private theorem n9254_0_0j10 : SpanFeatureComponent (atomOwner ⟨9254,by decide⟩) 135 (⟨478602107,707788800,by decide,by decide⟩ : ℚ) (⟨141811591,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9254_valid endpointValue9255_valid endpointPass9254_10
theorem atomReplay9254 : Numerics.SpanFeatureBounds (atomOwner ⟨9254,by decide⟩) (atomSpan ⟨9254,by decide⟩) (atomLeft ⟨9254,by decide⟩) (atomRight ⟨9254,by decide⟩) := by
  have hs : atomSpan ⟨9254,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9254,by decide⟩ = (⟨478602107,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9254,by decide⟩ = (⟨141811591,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9254_0_0j0
  · exact n9254_0_0j1
  · exact n9254_0_0j2
  · exact n9254_0_0j3
  · exact n9254_0_0j4
  · exact n9254_0_0j5
  · exact n9254_0_0j6
  · exact n9254_0_0j7
  · exact n9254_0_0j8
  · exact n9254_0_0j9
  · exact n9254_0_0j10
private theorem n9255_0_0j0 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9255_0_0v (by simp) n9255_0_0t0
private theorem n9255_0_0j1 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9255_0_0v (by simp) n9255_0_0t1
private theorem n9255_0_0j2 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9255_0_0v (by simp) n9255_0_0t2
private theorem n9255_0_0j3 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9255_0_0v (by simp) n9255_0_0t3
private theorem n9255_0_0j5 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9255_0_0v (by simp) n9255_0_0t5
private theorem n9255_0_0j6 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9255_0_0v (fun _ => activeSpan135) n9255_0_0t6
private theorem n9255_0_0j7 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9255_0_0v (by simp) n9255_0_0t7
private theorem n9255_0_0j8 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9255_0_0v (by simp) n9255_0_0t8
private theorem n9255_0_0j9 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9255_0_0v (by simp) n9255_0_0t9
private theorem n9255_0_0j4 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9255_valid endpointValue9256_valid endpointPass9255_4
private theorem n9255_0_0j10 : SpanFeatureComponent (atomOwner ⟨9255,by decide⟩) 135 (⟨141811591,209715200,by decide,by decide⟩ : ℚ) (⟨59828273,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9255_valid endpointValue9256_valid endpointPass9255_10
theorem atomReplay9255 : Numerics.SpanFeatureBounds (atomOwner ⟨9255,by decide⟩) (atomSpan ⟨9255,by decide⟩) (atomLeft ⟨9255,by decide⟩) (atomRight ⟨9255,by decide⟩) := by
  have hs : atomSpan ⟨9255,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9255,by decide⟩ = (⟨141811591,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9255,by decide⟩ = (⟨59828273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9255_0_0j0
  · exact n9255_0_0j1
  · exact n9255_0_0j2
  · exact n9255_0_0j3
  · exact n9255_0_0j4
  · exact n9255_0_0j5
  · exact n9255_0_0j6
  · exact n9255_0_0j7
  · exact n9255_0_0j8
  · exact n9255_0_0j9
  · exact n9255_0_0j10
private theorem n9256_0_0j0 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9256_0_0v (by simp) n9256_0_0t0
private theorem n9256_0_0j1 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9256_0_0v (by simp) n9256_0_0t1
private theorem n9256_0_0j2 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9256_0_0v (by simp) n9256_0_0t2
private theorem n9256_0_0j3 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9256_0_0v (by simp) n9256_0_0t3
private theorem n9256_0_0j5 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9256_0_0v (by simp) n9256_0_0t5
private theorem n9256_0_0j6 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9256_0_0v (fun _ => activeSpan135) n9256_0_0t6
private theorem n9256_0_0j7 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9256_0_0v (by simp) n9256_0_0t7
private theorem n9256_0_0j8 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9256_0_0v (by simp) n9256_0_0t8
private theorem n9256_0_0j9 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9256_0_0v (by simp) n9256_0_0t9
private theorem n9256_0_0j4 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9256_valid endpointValue9257_valid endpointPass9256_4
private theorem n9256_0_0j10 : SpanFeatureComponent (atomOwner ⟨9256,by decide⟩) 135 (⟨59828273,88473600,by decide,by decide⟩ : ℚ) (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9256_valid endpointValue9257_valid endpointPass9256_10
theorem atomReplay9256 : Numerics.SpanFeatureBounds (atomOwner ⟨9256,by decide⟩) (atomSpan ⟨9256,by decide⟩) (atomLeft ⟨9256,by decide⟩) (atomRight ⟨9256,by decide⟩) := by
  have hs : atomSpan ⟨9256,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9256,by decide⟩ = (⟨59828273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9256,by decide⟩ = (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9256_0_0j0
  · exact n9256_0_0j1
  · exact n9256_0_0j2
  · exact n9256_0_0j3
  · exact n9256_0_0j4
  · exact n9256_0_0j5
  · exact n9256_0_0j6
  · exact n9256_0_0j7
  · exact n9256_0_0j8
  · exact n9256_0_0j9
  · exact n9256_0_0j10
private theorem n9257_0_0j0 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9257_0_0v (by simp) n9257_0_0t0
private theorem n9257_0_0j1 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9257_0_0v (by simp) n9257_0_0t1
private theorem n9257_0_0j2 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9257_0_0v (by simp) n9257_0_0t2
private theorem n9257_0_0j3 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9257_0_0v (by simp) n9257_0_0t3
private theorem n9257_0_0j5 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9257_0_0v (by simp) n9257_0_0t5
private theorem n9257_0_0j6 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9257_0_0v (fun _ => activeSpan135) n9257_0_0t6
private theorem n9257_0_0j7 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9257_0_0v (by simp) n9257_0_0t7
private theorem n9257_0_0j8 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9257_0_0v (by simp) n9257_0_0t8
private theorem n9257_0_0j9 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9257_0_0v (by simp) n9257_0_0t9
private theorem n9257_0_0j4 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9257_valid endpointValue9258_valid endpointPass9257_4
private theorem n9257_0_0j10 : SpanFeatureComponent (atomOwner ⟨9257,by decide⟩) 135 (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) (⟨3545559,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9257_valid endpointValue9258_valid endpointPass9257_10
theorem atomReplay9257 : Numerics.SpanFeatureBounds (atomOwner ⟨9257,by decide⟩) (atomSpan ⟨9257,by decide⟩) (atomLeft ⟨9257,by decide⟩) (atomRight ⟨9257,by decide⟩) := by
  have hs : atomSpan ⟨9257,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9257,by decide⟩ = (⟨765821279,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9257,by decide⟩ = (⟨3545559,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9257_0_0j0
  · exact n9257_0_0j1
  · exact n9257_0_0j2
  · exact n9257_0_0j3
  · exact n9257_0_0j4
  · exact n9257_0_0j5
  · exact n9257_0_0j6
  · exact n9257_0_0j7
  · exact n9257_0_0j8
  · exact n9257_0_0j9
  · exact n9257_0_0j10
private theorem n9258_0_0j0 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9258_0_0v (by simp) n9258_0_0t0
private theorem n9258_0_0j1 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9258_0_0v (by simp) n9258_0_0t1
private theorem n9258_0_0j2 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9258_0_0v (by simp) n9258_0_0t2
private theorem n9258_0_0j3 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9258_0_0v (by simp) n9258_0_0t3
private theorem n9258_0_0j5 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9258_0_0v (by simp) n9258_0_0t5
private theorem n9258_0_0j6 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9258_0_0v (fun _ => activeSpan135) n9258_0_0t6
private theorem n9258_0_0j7 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9258_0_0v (by simp) n9258_0_0t7
private theorem n9258_0_0j8 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9258_0_0v (by simp) n9258_0_0t8
private theorem n9258_0_0j9 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9258_0_0v (by simp) n9258_0_0t9
private theorem n9258_0_0j4 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9258_valid endpointValue9259_valid endpointPass9258_4
private theorem n9258_0_0j10 : SpanFeatureComponent (atomOwner ⟨9258,by decide⟩) 135 (⟨3545559,5242880,by decide,by decide⟩ : ℚ) (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9258_valid endpointValue9259_valid endpointPass9258_10
theorem atomReplay9258 : Numerics.SpanFeatureBounds (atomOwner ⟨9258,by decide⟩) (atomSpan ⟨9258,by decide⟩) (atomLeft ⟨9258,by decide⟩) (atomRight ⟨9258,by decide⟩) := by
  have hs : atomSpan ⟨9258,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9258,by decide⟩ = (⟨3545559,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9258,by decide⟩ = (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9258_0_0j0
  · exact n9258_0_0j1
  · exact n9258_0_0j2
  · exact n9258_0_0j3
  · exact n9258_0_0j4
  · exact n9258_0_0j5
  · exact n9258_0_0j6
  · exact n9258_0_0j7
  · exact n9258_0_0j8
  · exact n9258_0_0j9
  · exact n9258_0_0j10
private theorem n9259_0_0j0 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9259_0_0v (by simp) n9259_0_0t0
private theorem n9259_0_0j1 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9259_0_0v (by simp) n9259_0_0t1
private theorem n9259_0_0j2 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9259_0_0v (by simp) n9259_0_0t2
private theorem n9259_0_0j3 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9259_0_0v (by simp) n9259_0_0t3
private theorem n9259_0_0j5 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9259_0_0v (by simp) n9259_0_0t5
private theorem n9259_0_0j6 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9259_0_0v (fun _ => activeSpan135) n9259_0_0t6
private theorem n9259_0_0j7 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9259_0_0v (by simp) n9259_0_0t7
private theorem n9259_0_0j8 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9259_0_0v (by simp) n9259_0_0t8
private theorem n9259_0_0j9 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9259_0_0v (by simp) n9259_0_0t9
private theorem n9259_0_0j4 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9259_valid endpointValue9260_valid endpointPass9259_4
private theorem n9259_0_0j10 : SpanFeatureComponent (atomOwner ⟨9259,by decide⟩) 135 (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) (⟨913,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9259_valid endpointValue9260_valid endpointPass9259_10
theorem atomReplay9259 : Numerics.SpanFeatureBounds (atomOwner ⟨9259,by decide⟩) (atomSpan ⟨9259,by decide⟩) (atomLeft ⟨9259,by decide⟩) (atomRight ⟨9259,by decide⟩) := by
  have hs : atomSpan ⟨9259,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9259,by decide⟩ = (⟨3829301441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9259,by decide⟩ = (⟨913,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9259_0_0j0
  · exact n9259_0_0j1
  · exact n9259_0_0j2
  · exact n9259_0_0j3
  · exact n9259_0_0j4
  · exact n9259_0_0j5
  · exact n9259_0_0j6
  · exact n9259_0_0j7
  · exact n9259_0_0j8
  · exact n9259_0_0j9
  · exact n9259_0_0j10
private theorem n9260_0_0j0 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9260_0_0v (by simp) n9260_0_0t0
private theorem n9260_0_0j1 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9260_0_0v (by simp) n9260_0_0t1
private theorem n9260_0_0j2 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9260_0_0v (by simp) n9260_0_0t2
private theorem n9260_0_0j3 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9260_0_0v (by simp) n9260_0_0t3
private theorem n9260_0_0j5 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9260_0_0v (by simp) n9260_0_0t5
private theorem n9260_0_0j6 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9260_0_0v (fun _ => activeSpan135) n9260_0_0t6
private theorem n9260_0_0j7 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9260_0_0v (by simp) n9260_0_0t7
private theorem n9260_0_0j8 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9260_0_0v (by simp) n9260_0_0t8
private theorem n9260_0_0j9 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9260_0_0v (by simp) n9260_0_0t9
private theorem n9260_0_0j4 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9260_valid endpointValue9261_valid endpointPass9260_4
private theorem n9260_0_0j10 : SpanFeatureComponent (atomOwner ⟨9260,by decide⟩) 135 (⟨913,1350,by decide,by decide⟩ : ℚ) (⟨141833261,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9260_valid endpointValue9261_valid endpointPass9260_10
theorem atomReplay9260 : Numerics.SpanFeatureBounds (atomOwner ⟨9260,by decide⟩) (atomSpan ⟨9260,by decide⟩) (atomLeft ⟨9260,by decide⟩) (atomRight ⟨9260,by decide⟩) := by
  have hs : atomSpan ⟨9260,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9260,by decide⟩ = (⟨913,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9260,by decide⟩ = (⟨141833261,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9260_0_0j0
  · exact n9260_0_0j1
  · exact n9260_0_0j2
  · exact n9260_0_0j3
  · exact n9260_0_0j4
  · exact n9260_0_0j5
  · exact n9260_0_0j6
  · exact n9260_0_0j7
  · exact n9260_0_0j8
  · exact n9260_0_0j9
  · exact n9260_0_0j10
private theorem n9261_0_0j0 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9261_0_0v (by simp) n9261_0_0t0
private theorem n9261_0_0j1 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9261_0_0v (by simp) n9261_0_0t1
private theorem n9261_0_0j2 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9261_0_0v (by simp) n9261_0_0t2
private theorem n9261_0_0j3 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9261_0_0v (by simp) n9261_0_0t3
private theorem n9261_0_0j5 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9261_0_0v (by simp) n9261_0_0t5
private theorem n9261_0_0j6 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9261_0_0v (fun _ => activeSpan135) n9261_0_0t6
private theorem n9261_0_0j7 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9261_0_0v (by simp) n9261_0_0t7
private theorem n9261_0_0j8 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9261_0_0v (by simp) n9261_0_0t8
private theorem n9261_0_0j9 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9261_0_0v (by simp) n9261_0_0t9
private theorem n9261_0_0j4 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9261_valid endpointValue9262_valid endpointPass9261_4
private theorem n9261_0_0j10 : SpanFeatureComponent (atomOwner ⟨9261,by decide⟩) 135 (⟨141833261,209715200,by decide,by decide⟩ : ℚ) (⟨95739923,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9261_valid endpointValue9262_valid endpointPass9261_10
theorem atomReplay9261 : Numerics.SpanFeatureBounds (atomOwner ⟨9261,by decide⟩) (atomSpan ⟨9261,by decide⟩) (atomLeft ⟨9261,by decide⟩) (atomRight ⟨9261,by decide⟩) := by
  have hs : atomSpan ⟨9261,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9261,by decide⟩ = (⟨141833261,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9261,by decide⟩ = (⟨95739923,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9261_0_0j0
  · exact n9261_0_0j1
  · exact n9261_0_0j2
  · exact n9261_0_0j3
  · exact n9261_0_0j4
  · exact n9261_0_0j5
  · exact n9261_0_0j6
  · exact n9261_0_0j7
  · exact n9261_0_0j8
  · exact n9261_0_0j9
  · exact n9261_0_0j10
private theorem n9262_0_0j0 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9262_0_0v (by simp) n9262_0_0t0
private theorem n9262_0_0j1 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9262_0_0v (by simp) n9262_0_0t1
private theorem n9262_0_0j2 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9262_0_0v (by simp) n9262_0_0t2
private theorem n9262_0_0j3 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9262_0_0v (by simp) n9262_0_0t3
private theorem n9262_0_0j5 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9262_0_0v (by simp) n9262_0_0t5
private theorem n9262_0_0j6 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9262_0_0v (fun _ => activeSpan135) n9262_0_0t6
private theorem n9262_0_0j7 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9262_0_0v (by simp) n9262_0_0t7
private theorem n9262_0_0j8 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9262_0_0v (by simp) n9262_0_0t8
private theorem n9262_0_0j9 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9262_0_0v (by simp) n9262_0_0t9
private theorem n9262_0_0j4 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9262_valid endpointValue9263_valid endpointPass9262_4
private theorem n9262_0_0j10 : SpanFeatureComponent (atomOwner ⟨9262,by decide⟩) 135 (⟨95739923,141557760,by decide,by decide⟩ : ℚ) (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9262_valid endpointValue9263_valid endpointPass9262_10
theorem atomReplay9262 : Numerics.SpanFeatureBounds (atomOwner ⟨9262,by decide⟩) (atomSpan ⟨9262,by decide⟩) (atomLeft ⟨9262,by decide⟩) (atomRight ⟨9262,by decide⟩) := by
  have hs : atomSpan ⟨9262,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9262,by decide⟩ = (⟨95739923,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9262,by decide⟩ = (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9262_0_0j0
  · exact n9262_0_0j1
  · exact n9262_0_0j2
  · exact n9262_0_0j3
  · exact n9262_0_0j4
  · exact n9262_0_0j5
  · exact n9262_0_0j6
  · exact n9262_0_0j7
  · exact n9262_0_0j8
  · exact n9262_0_0j9
  · exact n9262_0_0j10
private theorem n9263_0_0j0 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9263_0_0v (by simp) n9263_0_0t0
private theorem n9263_0_0j1 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9263_0_0v (by simp) n9263_0_0t1
private theorem n9263_0_0j2 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9263_0_0v (by simp) n9263_0_0t2
private theorem n9263_0_0j3 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9263_0_0v (by simp) n9263_0_0t3
private theorem n9263_0_0j5 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9263_0_0v (by simp) n9263_0_0t5
private theorem n9263_0_0j6 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9263_0_0v (fun _ => activeSpan135) n9263_0_0t6
private theorem n9263_0_0j7 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9263_0_0v (by simp) n9263_0_0t7
private theorem n9263_0_0j8 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9263_0_0v (by simp) n9263_0_0t8
private theorem n9263_0_0j9 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9263_0_0v (by simp) n9263_0_0t9
private theorem n9263_0_0j4 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9263_valid endpointValue9264_valid endpointPass9263_4
private theorem n9263_0_0j10 : SpanFeatureComponent (atomOwner ⟨9263,by decide⟩) 135 (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) (⟨2216317,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9263_valid endpointValue9264_valid endpointPass9263_10
theorem atomReplay9263 : Numerics.SpanFeatureBounds (atomOwner ⟨9263,by decide⟩) (atomSpan ⟨9263,by decide⟩) (atomLeft ⟨9263,by decide⟩) (atomRight ⟨9263,by decide⟩) := by
  have hs : atomSpan ⟨9263,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9263,by decide⟩ = (⟨765939233,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9263,by decide⟩ = (⟨2216317,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9263_0_0j0
  · exact n9263_0_0j1
  · exact n9263_0_0j2
  · exact n9263_0_0j3
  · exact n9263_0_0j4
  · exact n9263_0_0j5
  · exact n9263_0_0j6
  · exact n9263_0_0j7
  · exact n9263_0_0j8
  · exact n9263_0_0j9
  · exact n9263_0_0j10
private theorem n9264_0_0j0 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9264_0_0v (by simp) n9264_0_0t0
private theorem n9264_0_0j1 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9264_0_0v (by simp) n9264_0_0t1
private theorem n9264_0_0j2 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9264_0_0v (by simp) n9264_0_0t2
private theorem n9264_0_0j3 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9264_0_0v (by simp) n9264_0_0t3
private theorem n9264_0_0j5 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9264_0_0v (by simp) n9264_0_0t5
private theorem n9264_0_0j6 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9264_0_0v (fun _ => activeSpan135) n9264_0_0t6
private theorem n9264_0_0j7 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9264_0_0v (by simp) n9264_0_0t7
private theorem n9264_0_0j8 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9264_0_0v (by simp) n9264_0_0t8
private theorem n9264_0_0j9 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9264_0_0v (by simp) n9264_0_0t9
private theorem n9264_0_0j4 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9264_valid endpointValue9265_valid endpointPass9264_4
private theorem n9264_0_0j10 : SpanFeatureComponent (atomOwner ⟨9264,by decide⟩) 135 (⟨2216317,3276800,by decide,by decide⟩ : ℚ) (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9264_valid endpointValue9265_valid endpointPass9264_10
theorem atomReplay9264 : Numerics.SpanFeatureBounds (atomOwner ⟨9264,by decide⟩) (atomSpan ⟨9264,by decide⟩) (atomLeft ⟨9264,by decide⟩) (atomRight ⟨9264,by decide⟩) := by
  have hs : atomSpan ⟨9264,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9264,by decide⟩ = (⟨2216317,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9264,by decide⟩ = (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9264_0_0j0
  · exact n9264_0_0j1
  · exact n9264_0_0j2
  · exact n9264_0_0j3
  · exact n9264_0_0j4
  · exact n9264_0_0j5
  · exact n9264_0_0j6
  · exact n9264_0_0j7
  · exact n9264_0_0j8
  · exact n9264_0_0j9
  · exact n9264_0_0j10
private theorem n9265_0_0j0 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9265_0_0v (by simp) n9265_0_0t0
private theorem n9265_0_0j1 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9265_0_0v (by simp) n9265_0_0t1
private theorem n9265_0_0j2 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9265_0_0v (by simp) n9265_0_0t2
private theorem n9265_0_0j3 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9265_0_0v (by simp) n9265_0_0t3
private theorem n9265_0_0j5 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9265_0_0v (by simp) n9265_0_0t5
private theorem n9265_0_0j6 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9265_0_0v (fun _ => activeSpan135) n9265_0_0t6
private theorem n9265_0_0j7 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9265_0_0v (by simp) n9265_0_0t7
private theorem n9265_0_0j8 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9265_0_0v (by simp) n9265_0_0t8
private theorem n9265_0_0j9 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9265_0_0v (by simp) n9265_0_0t9
private theorem n9265_0_0j4 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9265_valid endpointValue9266_valid endpointPass9265_4
private theorem n9265_0_0j10 : SpanFeatureComponent (atomOwner ⟨9265,by decide⟩) 135 (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9265_valid endpointValue9266_valid endpointPass9265_10
theorem atomReplay9265 : Numerics.SpanFeatureBounds (atomOwner ⟨9265,by decide⟩) (atomSpan ⟨9265,by decide⟩) (atomLeft ⟨9265,by decide⟩) (atomRight ⟨9265,by decide⟩) := by
  have hs : atomSpan ⟨9265,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9265,by decide⟩ = (⟨6127753147,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9265,by decide⟩ = (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9265_0_0j0
  · exact n9265_0_0j1
  · exact n9265_0_0j2
  · exact n9265_0_0j3
  · exact n9265_0_0j4
  · exact n9265_0_0j5
  · exact n9265_0_0j6
  · exact n9265_0_0j7
  · exact n9265_0_0j8
  · exact n9265_0_0j9
  · exact n9265_0_0j10
private theorem n9266_0_0j0 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9266_0_0v (by simp) n9266_0_0t0
private theorem n9266_0_0j1 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9266_0_0v (by simp) n9266_0_0t1
private theorem n9266_0_0j2 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9266_0_0v (by simp) n9266_0_0t2
private theorem n9266_0_0j3 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9266_0_0v (by simp) n9266_0_0t3
private theorem n9266_0_0j5 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9266_0_0v (by simp) n9266_0_0t5
private theorem n9266_0_0j6 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9266_0_0v (fun _ => activeSpan135) n9266_0_0t6
private theorem n9266_0_0j7 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9266_0_0v (by simp) n9266_0_0t7
private theorem n9266_0_0j8 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9266_0_0v (by simp) n9266_0_0t8
private theorem n9266_0_0j9 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9266_0_0v (by simp) n9266_0_0t9
private theorem n9266_0_0j4 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9266_valid endpointValue9267_valid endpointPass9266_4
private theorem n9266_0_0j10 : SpanFeatureComponent (atomOwner ⟨9266,by decide⟩) 135 (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) (⟨45391951,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9266_valid endpointValue9267_valid endpointPass9266_10
theorem atomReplay9266 : Numerics.SpanFeatureBounds (atomOwner ⟨9266,by decide⟩) (atomSpan ⟨9266,by decide⟩) (atomLeft ⟨9266,by decide⟩) (atomRight ⟨9266,by decide⟩) := by
  have hs : atomSpan ⟨9266,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9266,by decide⟩ = (⟨3829895747,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9266,by decide⟩ = (⟨45391951,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9266_0_0j0
  · exact n9266_0_0j1
  · exact n9266_0_0j2
  · exact n9266_0_0j3
  · exact n9266_0_0j4
  · exact n9266_0_0j5
  · exact n9266_0_0j6
  · exact n9266_0_0j7
  · exact n9266_0_0j8
  · exact n9266_0_0j9
  · exact n9266_0_0j10
private theorem n9267_0_0j0 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9267_0_0v (by simp) n9267_0_0t0
private theorem n9267_0_0j1 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9267_0_0v (by simp) n9267_0_0t1
private theorem n9267_0_0j2 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9267_0_0v (by simp) n9267_0_0t2
private theorem n9267_0_0j3 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9267_0_0v (by simp) n9267_0_0t3
private theorem n9267_0_0j5 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9267_0_0v (by simp) n9267_0_0t5
private theorem n9267_0_0j6 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9267_0_0v (fun _ => activeSpan135) n9267_0_0t6
private theorem n9267_0_0j7 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9267_0_0v (by simp) n9267_0_0t7
private theorem n9267_0_0j8 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9267_0_0v (by simp) n9267_0_0t8
private theorem n9267_0_0j9 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9267_0_0v (by simp) n9267_0_0t9
private theorem n9267_0_0j4 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9267_valid endpointValue9268_valid endpointPass9267_4
private theorem n9267_0_0j10 : SpanFeatureComponent (atomOwner ⟨9267,by decide⟩) 135 (⟨45391951,67108864,by decide,by decide⟩ : ℚ) (⟨478749509,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9267_valid endpointValue9268_valid endpointPass9267_10
theorem atomReplay9267 : Numerics.SpanFeatureBounds (atomOwner ⟨9267,by decide⟩) (atomSpan ⟨9267,by decide⟩) (atomLeft ⟨9267,by decide⟩) (atomRight ⟨9267,by decide⟩) := by
  have hs : atomSpan ⟨9267,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9267,by decide⟩ = (⟨45391951,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9267,by decide⟩ = (⟨478749509,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9267_0_0j0
  · exact n9267_0_0j1
  · exact n9267_0_0j2
  · exact n9267_0_0j3
  · exact n9267_0_0j4
  · exact n9267_0_0j5
  · exact n9267_0_0j6
  · exact n9267_0_0j7
  · exact n9267_0_0j8
  · exact n9267_0_0j9
  · exact n9267_0_0j10
private theorem n9268_0_0j0 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9268_0_0v (by simp) n9268_0_0t0
private theorem n9268_0_0j1 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9268_0_0v (by simp) n9268_0_0t1
private theorem n9268_0_0j2 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9268_0_0v (by simp) n9268_0_0t2
private theorem n9268_0_0j3 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9268_0_0v (by simp) n9268_0_0t3
private theorem n9268_0_0j5 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9268_0_0v (by simp) n9268_0_0t5
private theorem n9268_0_0j6 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9268_0_0v (fun _ => activeSpan135) n9268_0_0t6
private theorem n9268_0_0j7 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9268_0_0v (by simp) n9268_0_0t7
private theorem n9268_0_0j8 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9268_0_0v (by simp) n9268_0_0t8
private theorem n9268_0_0j9 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9268_0_0v (by simp) n9268_0_0t9
private theorem n9268_0_0j4 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9268_valid endpointValue9269_valid endpointPass9268_4
private theorem n9268_0_0j10 : SpanFeatureComponent (atomOwner ⟨9268,by decide⟩) 135 (⟨478749509,707788800,by decide,by decide⟩ : ℚ) (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9268_valid endpointValue9269_valid endpointPass9268_10
theorem atomReplay9268 : Numerics.SpanFeatureBounds (atomOwner ⟨9268,by decide⟩) (atomSpan ⟨9268,by decide⟩) (atomLeft ⟨9268,by decide⟩) (atomRight ⟨9268,by decide⟩) := by
  have hs : atomSpan ⟨9268,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9268,by decide⟩ = (⟨478749509,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9268,by decide⟩ = (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9268_0_0j0
  · exact n9268_0_0j1
  · exact n9268_0_0j2
  · exact n9268_0_0j3
  · exact n9268_0_0j4
  · exact n9268_0_0j5
  · exact n9268_0_0j6
  · exact n9268_0_0j7
  · exact n9268_0_0j8
  · exact n9268_0_0j9
  · exact n9268_0_0j10
private theorem n9269_0_0j0 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9269_0_0v (by simp) n9269_0_0t0
private theorem n9269_0_0j1 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9269_0_0v (by simp) n9269_0_0t1
private theorem n9269_0_0j2 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9269_0_0v (by simp) n9269_0_0t2
private theorem n9269_0_0j3 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9269_0_0v (by simp) n9269_0_0t3
private theorem n9269_0_0j5 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9269_0_0v (by simp) n9269_0_0t5
private theorem n9269_0_0j6 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9269_0_0v (fun _ => activeSpan135) n9269_0_0t6
private theorem n9269_0_0j7 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9269_0_0v (by simp) n9269_0_0t7
private theorem n9269_0_0j8 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9269_0_0v (by simp) n9269_0_0t8
private theorem n9269_0_0j9 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9269_0_0v (by simp) n9269_0_0t9
private theorem n9269_0_0j4 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9269_valid endpointValue9270_valid endpointPass9269_4
private theorem n9269_0_0j10 : SpanFeatureComponent (atomOwner ⟨9269,by decide⟩) 135 (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) (⟨28371087,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9269_valid endpointValue9270_valid endpointPass9269_10
theorem atomReplay9269 : Numerics.SpanFeatureBounds (atomOwner ⟨9269,by decide⟩) (atomSpan ⟨9269,by decide⟩) (atomLeft ⟨9269,by decide⟩) (atomRight ⟨9269,by decide⟩) := by
  have hs : atomSpan ⟨9269,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9269,by decide⟩ = (⟨30640370923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9269,by decide⟩ = (⟨28371087,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9269_0_0j0
  · exact n9269_0_0j1
  · exact n9269_0_0j2
  · exact n9269_0_0j3
  · exact n9269_0_0j4
  · exact n9269_0_0j5
  · exact n9269_0_0j6
  · exact n9269_0_0j7
  · exact n9269_0_0j8
  · exact n9269_0_0j9
  · exact n9269_0_0j10
private theorem n9270_0_0j0 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9270_0_0v (by simp) n9270_0_0t0
private theorem n9270_0_0j1 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9270_0_0v (by simp) n9270_0_0t1
private theorem n9270_0_0j2 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9270_0_0v (by simp) n9270_0_0t2
private theorem n9270_0_0j3 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9270_0_0v (by simp) n9270_0_0t3
private theorem n9270_0_0j5 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9270_0_0v (by simp) n9270_0_0t5
private theorem n9270_0_0j6 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9270_0_0v (fun _ => activeSpan135) n9270_0_0t6
private theorem n9270_0_0j7 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9270_0_0v (by simp) n9270_0_0t7
private theorem n9270_0_0j8 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9270_0_0v (by simp) n9270_0_0t8
private theorem n9270_0_0j9 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9270_0_0v (by simp) n9270_0_0t9
private theorem n9270_0_0j4 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9270_valid endpointValue9271_valid endpointPass9270_4
private theorem n9270_0_0j10 : SpanFeatureComponent (atomOwner ⟨9270,by decide⟩) 135 (⟨28371087,41943040,by decide,by decide⟩ : ℚ) (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9270_valid endpointValue9271_valid endpointPass9270_10
theorem atomReplay9270 : Numerics.SpanFeatureBounds (atomOwner ⟨9270,by decide⟩) (atomSpan ⟨9270,by decide⟩) (atomLeft ⟨9270,by decide⟩) (atomRight ⟨9270,by decide⟩) := by
  have hs : atomSpan ⟨9270,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9270,by decide⟩ = (⟨28371087,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9270,by decide⟩ = (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9270_0_0j0
  · exact n9270_0_0j1
  · exact n9270_0_0j2
  · exact n9270_0_0j3
  · exact n9270_0_0j4
  · exact n9270_0_0j5
  · exact n9270_0_0j6
  · exact n9270_0_0j7
  · exact n9270_0_0j8
  · exact n9270_0_0j9
  · exact n9270_0_0j10
private theorem n9271_0_0j0 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9271_0_0v (by simp) n9271_0_0t0
private theorem n9271_0_0j1 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9271_0_0v (by simp) n9271_0_0t1
private theorem n9271_0_0j2 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9271_0_0v (by simp) n9271_0_0t2
private theorem n9271_0_0j3 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9271_0_0v (by simp) n9271_0_0t3
private theorem n9271_0_0j5 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9271_0_0v (by simp) n9271_0_0t5
private theorem n9271_0_0j6 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9271_0_0v (fun _ => activeSpan135) n9271_0_0t6
private theorem n9271_0_0j7 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9271_0_0v (by simp) n9271_0_0t7
private theorem n9271_0_0j8 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9271_0_0v (by simp) n9271_0_0t8
private theorem n9271_0_0j9 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9271_0_0v (by simp) n9271_0_0t9
private theorem n9271_0_0j4 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9271_valid endpointValue9272_valid endpointPass9271_4
private theorem n9271_0_0j10 : SpanFeatureComponent (atomOwner ⟨9271,by decide⟩) 135 (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) (⟨1496171,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9271_valid endpointValue9272_valid endpointPass9271_10
theorem atomReplay9271 : Numerics.SpanFeatureBounds (atomOwner ⟨9271,by decide⟩) (atomSpan ⟨9271,by decide⟩) (atomLeft ⟨9271,by decide⟩) (atomRight ⟨9271,by decide⟩) := by
  have hs : atomSpan ⟨9271,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9271,by decide⟩ = (⟨30641177681,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9271,by decide⟩ = (⟨1496171,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9271_0_0j0
  · exact n9271_0_0j1
  · exact n9271_0_0j2
  · exact n9271_0_0j3
  · exact n9271_0_0j4
  · exact n9271_0_0j5
  · exact n9271_0_0j6
  · exact n9271_0_0j7
  · exact n9271_0_0j8
  · exact n9271_0_0j9
  · exact n9271_0_0j10
private theorem n9272_0_0j0 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9272_0_0v (by simp) n9272_0_0t0
private theorem n9272_0_0j1 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9272_0_0v (by simp) n9272_0_0t1
private theorem n9272_0_0j2 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9272_0_0v (by simp) n9272_0_0t2
private theorem n9272_0_0j3 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9272_0_0v (by simp) n9272_0_0t3
private theorem n9272_0_0j5 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9272_0_0v (by simp) n9272_0_0t5
private theorem n9272_0_0j6 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9272_0_0v (fun _ => activeSpan135) n9272_0_0t6
private theorem n9272_0_0j7 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9272_0_0v (by simp) n9272_0_0t7
private theorem n9272_0_0j8 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9272_0_0v (by simp) n9272_0_0t8
private theorem n9272_0_0j9 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9272_0_0v (by simp) n9272_0_0t9
private theorem n9272_0_0j4 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9272_valid endpointValue9273_valid endpointPass9272_4
private theorem n9272_0_0j10 : SpanFeatureComponent (atomOwner ⟨9272,by decide⟩) 135 (⟨1496171,2211840,by decide,by decide⟩ : ℚ) (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9272_valid endpointValue9273_valid endpointPass9272_10
theorem atomReplay9272 : Numerics.SpanFeatureBounds (atomOwner ⟨9272,by decide⟩) (atomSpan ⟨9272,by decide⟩) (atomLeft ⟨9272,by decide⟩) (atomRight ⟨9272,by decide⟩) := by
  have hs : atomSpan ⟨9272,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9272,by decide⟩ = (⟨1496171,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9272,by decide⟩ = (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9272_0_0j0
  · exact n9272_0_0j1
  · exact n9272_0_0j2
  · exact n9272_0_0j3
  · exact n9272_0_0j4
  · exact n9272_0_0j5
  · exact n9272_0_0j6
  · exact n9272_0_0j7
  · exact n9272_0_0j8
  · exact n9272_0_0j9
  · exact n9272_0_0j10
private theorem n9273_0_0j0 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9273_0_0v (by simp) n9273_0_0t0
private theorem n9273_0_0j1 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9273_0_0v (by simp) n9273_0_0t1
private theorem n9273_0_0j2 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9273_0_0v (by simp) n9273_0_0t2
private theorem n9273_0_0j3 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9273_0_0v (by simp) n9273_0_0t3
private theorem n9273_0_0j5 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9273_0_0v (by simp) n9273_0_0t5
private theorem n9273_0_0j6 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9273_0_0v (fun _ => activeSpan135) n9273_0_0t6
private theorem n9273_0_0j7 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9273_0_0v (by simp) n9273_0_0t7
private theorem n9273_0_0j8 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9273_0_0v (by simp) n9273_0_0t8
private theorem n9273_0_0j9 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9273_0_0v (by simp) n9273_0_0t9
private theorem n9273_0_0j4 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9273_valid endpointValue9274_valid endpointPass9273_4
private theorem n9273_0_0j10 : SpanFeatureComponent (atomOwner ⟨9273,by decide⟩) 135 (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9273_valid endpointValue9274_valid endpointPass9273_10
theorem atomReplay9273 : Numerics.SpanFeatureBounds (atomOwner ⟨9273,by decide⟩) (atomSpan ⟨9273,by decide⟩) (atomLeft ⟨9273,by decide⟩) (atomRight ⟨9273,by decide⟩) := by
  have hs : atomSpan ⟨9273,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9273,by decide⟩ = (⟨1134888413,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9273,by decide⟩ = (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9273_0_0j0
  · exact n9273_0_0j1
  · exact n9273_0_0j2
  · exact n9273_0_0j3
  · exact n9273_0_0j4
  · exact n9273_0_0j5
  · exact n9273_0_0j6
  · exact n9273_0_0j7
  · exact n9273_0_0j8
  · exact n9273_0_0j9
  · exact n9273_0_0j10
private theorem n9274_0_0j0 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9274_0_0v (by simp) n9274_0_0t0
private theorem n9274_0_0j1 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9274_0_0v (by simp) n9274_0_0t1
private theorem n9274_0_0j2 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9274_0_0v (by simp) n9274_0_0t2
private theorem n9274_0_0j3 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9274_0_0v (by simp) n9274_0_0t3
private theorem n9274_0_0j5 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9274_0_0v (by simp) n9274_0_0t5
private theorem n9274_0_0j6 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9274_0_0v (fun _ => activeSpan135) n9274_0_0t6
private theorem n9274_0_0j7 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9274_0_0v (by simp) n9274_0_0t7
private theorem n9274_0_0j8 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9274_0_0v (by simp) n9274_0_0t8
private theorem n9274_0_0j9 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9274_0_0v (by simp) n9274_0_0t9
private theorem n9274_0_0j4 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9274_valid endpointValue9275_valid endpointPass9274_4
private theorem n9274_0_0j10 : SpanFeatureComponent (atomOwner ⟨9274,by decide⟩) 135 (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9274_valid endpointValue9275_valid endpointPass9274_10
theorem atomReplay9274 : Numerics.SpanFeatureBounds (atomOwner ⟨9274,by decide⟩) (atomSpan ⟨9274,by decide⟩) (atomLeft ⟨9274,by decide⟩) (atomRight ⟨9274,by decide⟩) := by
  have hs : atomSpan ⟨9274,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9274,by decide⟩ = (⟨3830299111,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9274,by decide⟩ = (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9274_0_0j0
  · exact n9274_0_0j1
  · exact n9274_0_0j2
  · exact n9274_0_0j3
  · exact n9274_0_0j4
  · exact n9274_0_0j5
  · exact n9274_0_0j6
  · exact n9274_0_0j7
  · exact n9274_0_0j8
  · exact n9274_0_0j9
  · exact n9274_0_0j10
private theorem n9275_0_0j0 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9275_0_0v (by simp) n9275_0_0t0
private theorem n9275_0_0j1 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9275_0_0v (by simp) n9275_0_0t1
private theorem n9275_0_0j2 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9275_0_0v (by simp) n9275_0_0t2
private theorem n9275_0_0j3 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9275_0_0v (by simp) n9275_0_0t3
private theorem n9275_0_0j5 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9275_0_0v (by simp) n9275_0_0t5
private theorem n9275_0_0j6 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9275_0_0v (fun _ => activeSpan135) n9275_0_0t6
private theorem n9275_0_0j7 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9275_0_0v (by simp) n9275_0_0t7
private theorem n9275_0_0j8 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9275_0_0v (by simp) n9275_0_0t8
private theorem n9275_0_0j9 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9275_0_0v (by simp) n9275_0_0t9
private theorem n9275_0_0j4 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9275_valid endpointValue9276_valid endpointPass9275_4
private theorem n9275_0_0j10 : SpanFeatureComponent (atomOwner ⟨9275,by decide⟩) 135 (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) (⟨17733337,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9275_valid endpointValue9276_valid endpointPass9275_10
theorem atomReplay9275 : Numerics.SpanFeatureBounds (atomOwner ⟨9275,by decide⟩) (atomSpan ⟨9275,by decide⟩) (atomLeft ⟨9275,by decide⟩) (atomRight ⟨9275,by decide⟩) := by
  have hs : atomSpan ⟨9275,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9275,by decide⟩ = (⟨6128559857,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9275,by decide⟩ = (⟨17733337,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9275_0_0j0
  · exact n9275_0_0j1
  · exact n9275_0_0j2
  · exact n9275_0_0j3
  · exact n9275_0_0j4
  · exact n9275_0_0j5
  · exact n9275_0_0j6
  · exact n9275_0_0j7
  · exact n9275_0_0j8
  · exact n9275_0_0j9
  · exact n9275_0_0j10
private theorem n9276_0_0j0 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9276_0_0v (by simp) n9276_0_0t0
private theorem n9276_0_0j1 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9276_0_0v (by simp) n9276_0_0t1
private theorem n9276_0_0j2 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9276_0_0v (by simp) n9276_0_0t2
private theorem n9276_0_0j3 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9276_0_0v (by simp) n9276_0_0t3
private theorem n9276_0_0j5 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9276_0_0v (by simp) n9276_0_0t5
private theorem n9276_0_0j6 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9276_0_0v (fun _ => activeSpan135) n9276_0_0t6
private theorem n9276_0_0j7 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9276_0_0v (by simp) n9276_0_0t7
private theorem n9276_0_0j8 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9276_0_0v (by simp) n9276_0_0t8
private theorem n9276_0_0j9 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9276_0_0v (by simp) n9276_0_0t9
private theorem n9276_0_0j4 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9276_valid endpointValue9277_valid endpointPass9276_4
private theorem n9276_0_0j10 : SpanFeatureComponent (atomOwner ⟨9276,by decide⟩) 135 (⟨17733337,26214400,by decide,by decide⟩ : ℚ) (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9276_valid endpointValue9277_valid endpointPass9276_10
theorem atomReplay9276 : Numerics.SpanFeatureBounds (atomOwner ⟨9276,by decide⟩) (atomSpan ⟨9276,by decide⟩) (atomLeft ⟨9276,by decide⟩) (atomRight ⟨9276,by decide⟩) := by
  have hs : atomSpan ⟨9276,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9276,by decide⟩ = (⟨17733337,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9276,by decide⟩ = (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9276_0_0j0
  · exact n9276_0_0j1
  · exact n9276_0_0j2
  · exact n9276_0_0j3
  · exact n9276_0_0j4
  · exact n9276_0_0j5
  · exact n9276_0_0j6
  · exact n9276_0_0j7
  · exact n9276_0_0j8
  · exact n9276_0_0j9
  · exact n9276_0_0j10
private theorem n9277_0_0j0 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9277_0_0v (by simp) n9277_0_0t0
private theorem n9277_0_0j1 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9277_0_0v (by simp) n9277_0_0t1
private theorem n9277_0_0j2 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9277_0_0v (by simp) n9277_0_0t2
private theorem n9277_0_0j3 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9277_0_0v (by simp) n9277_0_0t3
private theorem n9277_0_0j5 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9277_0_0v (by simp) n9277_0_0t5
private theorem n9277_0_0j6 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9277_0_0v (fun _ => activeSpan135) n9277_0_0t6
private theorem n9277_0_0j7 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9277_0_0v (by simp) n9277_0_0t7
private theorem n9277_0_0j8 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9277_0_0v (by simp) n9277_0_0t8
private theorem n9277_0_0j9 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9277_0_0v (by simp) n9277_0_0t9
private theorem n9277_0_0j4 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9277_valid endpointValue9278_valid endpointPass9277_4
private theorem n9277_0_0j10 : SpanFeatureComponent (atomOwner ⟨9277,by decide⟩) 135 (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9277_valid endpointValue9278_valid endpointPass9277_10
theorem atomReplay9277 : Numerics.SpanFeatureBounds (atomOwner ⟨9277,by decide⟩) (atomSpan ⟨9277,by decide⟩) (atomLeft ⟨9277,by decide⟩) (atomRight ⟨9277,by decide⟩) := by
  have hs : atomSpan ⟨9277,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9277,by decide⟩ = (⟨6128722807,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9277,by decide⟩ = (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9277_0_0j0
  · exact n9277_0_0j1
  · exact n9277_0_0j2
  · exact n9277_0_0j3
  · exact n9277_0_0j4
  · exact n9277_0_0j5
  · exact n9277_0_0j6
  · exact n9277_0_0j7
  · exact n9277_0_0j8
  · exact n9277_0_0j9
  · exact n9277_0_0j10
private theorem n9278_0_0j0 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9278_0_0v (by simp) n9278_0_0t0
private theorem n9278_0_0j1 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9278_0_0v (by simp) n9278_0_0t1
private theorem n9278_0_0j2 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9278_0_0v (by simp) n9278_0_0t2
private theorem n9278_0_0j3 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9278_0_0v (by simp) n9278_0_0t3
private theorem n9278_0_0j5 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9278_0_0v (by simp) n9278_0_0t5
private theorem n9278_0_0j6 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9278_0_0v (fun _ => activeSpan135) n9278_0_0t6
private theorem n9278_0_0j7 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9278_0_0v (by simp) n9278_0_0t7
private theorem n9278_0_0j8 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9278_0_0v (by simp) n9278_0_0t8
private theorem n9278_0_0j9 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9278_0_0v (by simp) n9278_0_0t9
private theorem n9278_0_0j4 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9278_valid endpointValue9279_valid endpointPass9278_4
private theorem n9278_0_0j10 : SpanFeatureComponent (atomOwner ⟨9278,by decide⟩) 135 (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9278_valid endpointValue9279_valid endpointPass9278_10
theorem atomReplay9278 : Numerics.SpanFeatureBounds (atomOwner ⟨9278,by decide⟩) (atomSpan ⟨9278,by decide⟩) (atomLeft ⟨9278,by decide⟩) (atomRight ⟨9278,by decide⟩) := by
  have hs : atomSpan ⟨9278,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9278,by decide⟩ = (⟨3830502797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9278,by decide⟩ = (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9278_0_0j0
  · exact n9278_0_0j1
  · exact n9278_0_0j2
  · exact n9278_0_0j3
  · exact n9278_0_0j4
  · exact n9278_0_0j5
  · exact n9278_0_0j6
  · exact n9278_0_0j7
  · exact n9278_0_0j8
  · exact n9278_0_0j9
  · exact n9278_0_0j10
private theorem n9279_0_0j0 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9279_0_0v (by simp) n9279_0_0t0
private theorem n9279_0_0j1 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9279_0_0v (by simp) n9279_0_0t1
private theorem n9279_0_0j2 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9279_0_0v (by simp) n9279_0_0t2
private theorem n9279_0_0j3 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9279_0_0v (by simp) n9279_0_0t3
private theorem n9279_0_0j5 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9279_0_0v (by simp) n9279_0_0t5
private theorem n9279_0_0j6 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9279_0_0v (fun _ => activeSpan135) n9279_0_0t6
private theorem n9279_0_0j7 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9279_0_0v (by simp) n9279_0_0t7
private theorem n9279_0_0j8 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9279_0_0v (by simp) n9279_0_0t8
private theorem n9279_0_0j9 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9279_0_0v (by simp) n9279_0_0t9
private theorem n9279_0_0j4 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9279_valid endpointValue9280_valid endpointPass9279_4
private theorem n9279_0_0j10 : SpanFeatureComponent (atomOwner ⟨9279,by decide⟩) 135 (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) (⟨11970641,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9279_valid endpointValue9280_valid endpointPass9279_10
theorem atomReplay9279 : Numerics.SpanFeatureBounds (atomOwner ⟨9279,by decide⟩) (atomSpan ⟨9279,by decide⟩) (atomLeft ⟨9279,by decide⟩) (atomRight ⟨9279,by decide⟩) := by
  have hs : atomSpan ⟨9279,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9279,by decide⟩ = (⟨1134978939,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9279,by decide⟩ = (⟨11970641,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9279_0_0j0
  · exact n9279_0_0j1
  · exact n9279_0_0j2
  · exact n9279_0_0j3
  · exact n9279_0_0j4
  · exact n9279_0_0j5
  · exact n9279_0_0j6
  · exact n9279_0_0j7
  · exact n9279_0_0j8
  · exact n9279_0_0j9
  · exact n9279_0_0j10

theorem replayPart289 : CoversIndices AtomReplayed 9248 9280 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9248 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9248
  · intro h
    exact atomReplay9249
  · intro h
    exact atomReplay9250
  · intro h
    exact atomReplay9251
  · intro h
    exact atomReplay9252
  · intro h
    exact atomReplay9253
  · intro h
    exact atomReplay9254
  · intro h
    exact atomReplay9255
  · intro h
    exact atomReplay9256
  · intro h
    exact atomReplay9257
  · intro h
    exact atomReplay9258
  · intro h
    exact atomReplay9259
  · intro h
    exact atomReplay9260
  · intro h
    exact atomReplay9261
  · intro h
    exact atomReplay9262
  · intro h
    exact atomReplay9263
  · intro h
    exact atomReplay9264
  · intro h
    exact atomReplay9265
  · intro h
    exact atomReplay9266
  · intro h
    exact atomReplay9267
  · intro h
    exact atomReplay9268
  · intro h
    exact atomReplay9269
  · intro h
    exact atomReplay9270
  · intro h
    exact atomReplay9271
  · intro h
    exact atomReplay9272
  · intro h
    exact atomReplay9273
  · intro h
    exact atomReplay9274
  · intro h
    exact atomReplay9275
  · intro h
    exact atomReplay9276
  · intro h
    exact atomReplay9277
  · intro h
    exact atomReplay9278
  · intro h
    exact atomReplay9279
end Frankl.CertificateFeature
