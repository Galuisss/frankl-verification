import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part075
import Frankl.CertificateFeatureReplay.Part073
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2400_0_0j0 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2400_0_0v (by simp) n2400_0_0t0
private theorem n2400_0_0j1 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2400_0_0v (by simp) n2400_0_0t1
private theorem n2400_0_0j2 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2400_0_0v (by simp) n2400_0_0t2
private theorem n2400_0_0j3 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2400_0_0v (by simp) n2400_0_0t3
private theorem n2400_0_0j5 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2400_0_0v (by simp) n2400_0_0t5
private theorem n2400_0_0j6 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2400_0_0v (fun _ => activeSpan123) n2400_0_0t6
private theorem n2400_0_0j7 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2400_0_0v (by simp) n2400_0_0t7
private theorem n2400_0_0j8 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2400_0_0v (by simp) n2400_0_0t8
private theorem n2400_0_0j9 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2400_0_0v (by simp) n2400_0_0t9
private theorem n2400_0_0j4 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2400_valid endpointValue2401_valid endpointPass2400_4
private theorem n2400_0_0j10 : SpanFeatureComponent (atomOwner ⟨2400,by decide⟩) 123 (⟨438376051,707788800,by decide,by decide⟩ : ℚ) (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2400_valid endpointValue2401_valid endpointPass2400_10
theorem atomReplay2400 : Numerics.SpanFeatureBounds (atomOwner ⟨2400,by decide⟩) (atomSpan ⟨2400,by decide⟩) (atomLeft ⟨2400,by decide⟩) (atomRight ⟨2400,by decide⟩) := by
  have hs : atomSpan ⟨2400,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2400,by decide⟩ = (⟨438376051,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2400,by decide⟩ = (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2400_0_0j0
  · exact n2400_0_0j1
  · exact n2400_0_0j2
  · exact n2400_0_0j3
  · exact n2400_0_0j4
  · exact n2400_0_0j5
  · exact n2400_0_0j6
  · exact n2400_0_0j7
  · exact n2400_0_0j8
  · exact n2400_0_0j9
  · exact n2400_0_0j10
private theorem n2401_0_0j0 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2401_0_0v (by simp) n2401_0_0t0
private theorem n2401_0_0j1 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2401_0_0v (by simp) n2401_0_0t1
private theorem n2401_0_0j2 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2401_0_0v (by simp) n2401_0_0t2
private theorem n2401_0_0j3 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2401_0_0v (by simp) n2401_0_0t3
private theorem n2401_0_0j5 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2401_0_0v (by simp) n2401_0_0t5
private theorem n2401_0_0j6 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2401_0_0v (fun _ => activeSpan123) n2401_0_0t6
private theorem n2401_0_0j7 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2401_0_0v (by simp) n2401_0_0t7
private theorem n2401_0_0j8 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2401_0_0v (by simp) n2401_0_0t8
private theorem n2401_0_0j9 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2401_0_0v (by simp) n2401_0_0t9
private theorem n2401_0_0j4 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2401_valid endpointValue2402_valid endpointPass2401_4
private theorem n2401_0_0j10 : SpanFeatureComponent (atomOwner ⟨2401,by decide⟩) 123 (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) (⟨2029607,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2401_valid endpointValue2402_valid endpointPass2401_10
theorem atomReplay2401 : Numerics.SpanFeatureBounds (atomOwner ⟨2401,by decide⟩) (atomSpan ⟨2401,by decide⟩) (atomLeft ⟨2401,by decide⟩) (atomRight ⟨2401,by decide⟩) := by
  have hs : atomSpan ⟨2401,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2401,by decide⟩ = (⟨3507084973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2401,by decide⟩ = (⟨2029607,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2401_0_0j0
  · exact n2401_0_0j1
  · exact n2401_0_0j2
  · exact n2401_0_0j3
  · exact n2401_0_0j4
  · exact n2401_0_0j5
  · exact n2401_0_0j6
  · exact n2401_0_0j7
  · exact n2401_0_0j8
  · exact n2401_0_0j9
  · exact n2401_0_0j10
private theorem n2402_0_0j0 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2402_0_0v (by simp) n2402_0_0t0
private theorem n2402_0_0j1 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2402_0_0v (by simp) n2402_0_0t1
private theorem n2402_0_0j2 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2402_0_0v (by simp) n2402_0_0t2
private theorem n2402_0_0j3 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2402_0_0v (by simp) n2402_0_0t3
private theorem n2402_0_0j5 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2402_0_0v (by simp) n2402_0_0t5
private theorem n2402_0_0j6 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2402_0_0v (fun _ => activeSpan123) n2402_0_0t6
private theorem n2402_0_0j7 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2402_0_0v (by simp) n2402_0_0t7
private theorem n2402_0_0j8 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2402_0_0v (by simp) n2402_0_0t8
private theorem n2402_0_0j9 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2402_0_0v (by simp) n2402_0_0t9
private theorem n2402_0_0j4 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2402_valid endpointValue2403_valid endpointPass2402_4
private theorem n2402_0_0j10 : SpanFeatureComponent (atomOwner ⟨2402,by decide⟩) 123 (⟨2029607,3276800,by decide,by decide⟩ : ℚ) (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2402_valid endpointValue2403_valid endpointPass2402_10
theorem atomReplay2402 : Numerics.SpanFeatureBounds (atomOwner ⟨2402,by decide⟩) (atomSpan ⟨2402,by decide⟩) (atomLeft ⟨2402,by decide⟩) (atomRight ⟨2402,by decide⟩) := by
  have hs : atomSpan ⟨2402,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2402,by decide⟩ = (⟨2029607,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2402,by decide⟩ = (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2402_0_0j0
  · exact n2402_0_0j1
  · exact n2402_0_0j2
  · exact n2402_0_0j3
  · exact n2402_0_0j4
  · exact n2402_0_0j5
  · exact n2402_0_0j6
  · exact n2402_0_0j7
  · exact n2402_0_0j8
  · exact n2402_0_0j9
  · exact n2402_0_0j10
private theorem n2403_0_0j0 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2403_0_0v (by simp) n2403_0_0t0
private theorem n2403_0_0j1 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2403_0_0v (by simp) n2403_0_0t1
private theorem n2403_0_0j2 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2403_0_0v (by simp) n2403_0_0t2
private theorem n2403_0_0j3 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2403_0_0v (by simp) n2403_0_0t3
private theorem n2403_0_0j5 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2403_0_0v (by simp) n2403_0_0t5
private theorem n2403_0_0j6 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2403_0_0v (fun _ => activeSpan123) n2403_0_0t6
private theorem n2403_0_0j7 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2403_0_0v (by simp) n2403_0_0t7
private theorem n2403_0_0j8 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2403_0_0v (by simp) n2403_0_0t8
private theorem n2403_0_0j9 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2403_0_0v (by simp) n2403_0_0t9
private theorem n2403_0_0j4 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2403_valid endpointValue2404_valid endpointPass2403_4
private theorem n2403_0_0j10 : SpanFeatureComponent (atomOwner ⟨2403,by decide⟩) 123 (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) (⟨438413849,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2403_valid endpointValue2404_valid endpointPass2403_10
theorem atomReplay2403 : Numerics.SpanFeatureBounds (atomOwner ⟨2403,by decide⟩) (atomSpan ⟨2403,by decide⟩) (atomLeft ⟨2403,by decide⟩) (atomRight ⟨2403,by decide⟩) := by
  have hs : atomSpan ⟨2403,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2403,by decide⟩ = (⟨3507236171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2403,by decide⟩ = (⟨438413849,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2403_0_0j0
  · exact n2403_0_0j1
  · exact n2403_0_0j2
  · exact n2403_0_0j3
  · exact n2403_0_0j4
  · exact n2403_0_0j5
  · exact n2403_0_0j6
  · exact n2403_0_0j7
  · exact n2403_0_0j8
  · exact n2403_0_0j9
  · exact n2403_0_0j10
private theorem n2404_0_0j0 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2404_0_0v (by simp) n2404_0_0t0
private theorem n2404_0_0j1 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2404_0_0v (by simp) n2404_0_0t1
private theorem n2404_0_0j2 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2404_0_0v (by simp) n2404_0_0t2
private theorem n2404_0_0j3 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2404_0_0v (by simp) n2404_0_0t3
private theorem n2404_0_0j5 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2404_0_0v (by simp) n2404_0_0t5
private theorem n2404_0_0j6 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2404_0_0v (fun _ => activeSpan123) n2404_0_0t6
private theorem n2404_0_0j7 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2404_0_0v (by simp) n2404_0_0t7
private theorem n2404_0_0j8 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2404_0_0v (by simp) n2404_0_0t8
private theorem n2404_0_0j9 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2404_0_0v (by simp) n2404_0_0t9
private theorem n2404_0_0j4 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2404_valid endpointValue2405_valid endpointPass2404_4
private theorem n2404_0_0j10 : SpanFeatureComponent (atomOwner ⟨2404,by decide⟩) 123 (⟨438413849,707788800,by decide,by decide⟩ : ℚ) (⟨129903139,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2404_valid endpointValue2405_valid endpointPass2404_10
theorem atomReplay2404 : Numerics.SpanFeatureBounds (atomOwner ⟨2404,by decide⟩) (atomSpan ⟨2404,by decide⟩) (atomLeft ⟨2404,by decide⟩) (atomRight ⟨2404,by decide⟩) := by
  have hs : atomSpan ⟨2404,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2404,by decide⟩ = (⟨438413849,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2404,by decide⟩ = (⟨129903139,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2404_0_0j0
  · exact n2404_0_0j1
  · exact n2404_0_0j2
  · exact n2404_0_0j3
  · exact n2404_0_0j4
  · exact n2404_0_0j5
  · exact n2404_0_0j6
  · exact n2404_0_0j7
  · exact n2404_0_0j8
  · exact n2404_0_0j9
  · exact n2404_0_0j10
private theorem n2405_0_0j0 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2405_0_0v (by simp) n2405_0_0t0
private theorem n2405_0_0j1 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2405_0_0v (by simp) n2405_0_0t1
private theorem n2405_0_0j2 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2405_0_0v (by simp) n2405_0_0t2
private theorem n2405_0_0j3 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2405_0_0v (by simp) n2405_0_0t3
private theorem n2405_0_0j5 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2405_0_0v (by simp) n2405_0_0t5
private theorem n2405_0_0j6 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2405_0_0v (fun _ => activeSpan123) n2405_0_0t6
private theorem n2405_0_0j7 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2405_0_0v (by simp) n2405_0_0t7
private theorem n2405_0_0j8 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2405_0_0v (by simp) n2405_0_0t8
private theorem n2405_0_0j9 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2405_0_0v (by simp) n2405_0_0t9
private theorem n2405_0_0j4 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2405_valid endpointValue2406_valid endpointPass2405_4
private theorem n2405_0_0j10 : SpanFeatureComponent (atomOwner ⟨2405,by decide⟩) 123 (⟨129903139,209715200,by decide,by decide⟩ : ℚ) (⟨856313,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2405_valid endpointValue2406_valid endpointPass2405_10
theorem atomReplay2405 : Numerics.SpanFeatureBounds (atomOwner ⟨2405,by decide⟩) (atomSpan ⟨2405,by decide⟩) (atomLeft ⟨2405,by decide⟩) (atomRight ⟨2405,by decide⟩) := by
  have hs : atomSpan ⟨2405,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2405,by decide⟩ = (⟨129903139,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2405,by decide⟩ = (⟨856313,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2405_0_0j0
  · exact n2405_0_0j1
  · exact n2405_0_0j2
  · exact n2405_0_0j3
  · exact n2405_0_0j4
  · exact n2405_0_0j5
  · exact n2405_0_0j6
  · exact n2405_0_0j7
  · exact n2405_0_0j8
  · exact n2405_0_0j9
  · exact n2405_0_0j10
private theorem n2406_0_0j0 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2406_0_0v (by simp) n2406_0_0t0
private theorem n2406_0_0j1 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2406_0_0v (by simp) n2406_0_0t1
private theorem n2406_0_0j2 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2406_0_0v (by simp) n2406_0_0t2
private theorem n2406_0_0j3 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2406_0_0v (by simp) n2406_0_0t3
private theorem n2406_0_0j5 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2406_0_0v (by simp) n2406_0_0t5
private theorem n2406_0_0j6 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2406_0_0v (fun _ => activeSpan123) n2406_0_0t6
private theorem n2406_0_0j7 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2406_0_0v (by simp) n2406_0_0t7
private theorem n2406_0_0j8 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2406_0_0v (by simp) n2406_0_0t8
private theorem n2406_0_0j9 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2406_0_0v (by simp) n2406_0_0t9
private theorem n2406_0_0j4 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2406_valid endpointValue2407_valid endpointPass2406_4
private theorem n2406_0_0j10 : SpanFeatureComponent (atomOwner ⟨2406,by decide⟩) 123 (⟨856313,1382400,by decide,by decide⟩ : ℚ) (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2406_valid endpointValue2407_valid endpointPass2406_10
theorem atomReplay2406 : Numerics.SpanFeatureBounds (atomOwner ⟨2406,by decide⟩) (atomSpan ⟨2406,by decide⟩) (atomLeft ⟨2406,by decide⟩) (atomRight ⟨2406,by decide⟩) := by
  have hs : atomSpan ⟨2406,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2406,by decide⟩ = (⟨856313,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2406,by decide⟩ = (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2406_0_0j0
  · exact n2406_0_0j1
  · exact n2406_0_0j2
  · exact n2406_0_0j3
  · exact n2406_0_0j4
  · exact n2406_0_0j5
  · exact n2406_0_0j6
  · exact n2406_0_0j7
  · exact n2406_0_0j8
  · exact n2406_0_0j9
  · exact n2406_0_0j10
private theorem n2407_0_0j0 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2407_0_0v (by simp) n2407_0_0t0
private theorem n2407_0_0j1 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2407_0_0v (by simp) n2407_0_0t1
private theorem n2407_0_0j2 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2407_0_0v (by simp) n2407_0_0t2
private theorem n2407_0_0j3 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2407_0_0v (by simp) n2407_0_0t3
private theorem n2407_0_0j5 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2407_0_0v (by simp) n2407_0_0t5
private theorem n2407_0_0j6 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2407_0_0v (fun _ => activeSpan123) n2407_0_0t6
private theorem n2407_0_0j7 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2407_0_0v (by simp) n2407_0_0t7
private theorem n2407_0_0j8 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2407_0_0v (by simp) n2407_0_0t8
private theorem n2407_0_0j9 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2407_0_0v (by simp) n2407_0_0t9
private theorem n2407_0_0j4 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2407_valid endpointValue2408_valid endpointPass2407_4
private theorem n2407_0_0j10 : SpanFeatureComponent (atomOwner ⟨2407,by decide⟩) 123 (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) (⟨16238901,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2407_valid endpointValue2408_valid endpointPass2407_10
theorem atomReplay2407 : Numerics.SpanFeatureBounds (atomOwner ⟨2407,by decide⟩) (atomSpan ⟨2407,by decide⟩) (atomLeft ⟨2407,by decide⟩) (atomRight ⟨2407,by decide⟩) := by
  have hs : atomSpan ⟨2407,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2407,by decide⟩ = (⟨3507530671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2407,by decide⟩ = (⟨16238901,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2407_0_0j0
  · exact n2407_0_0j1
  · exact n2407_0_0j2
  · exact n2407_0_0j3
  · exact n2407_0_0j4
  · exact n2407_0_0j5
  · exact n2407_0_0j6
  · exact n2407_0_0j7
  · exact n2407_0_0j8
  · exact n2407_0_0j9
  · exact n2407_0_0j10
private theorem n2408_0_0j0 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2408_0_0v (by simp) n2408_0_0t0
private theorem n2408_0_0j1 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2408_0_0v (by simp) n2408_0_0t1
private theorem n2408_0_0j2 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2408_0_0v (by simp) n2408_0_0t2
private theorem n2408_0_0j3 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2408_0_0v (by simp) n2408_0_0t3
private theorem n2408_0_0j5 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2408_0_0v (by simp) n2408_0_0t5
private theorem n2408_0_0j6 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2408_0_0v (fun _ => activeSpan123) n2408_0_0t6
private theorem n2408_0_0j7 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2408_0_0v (by simp) n2408_0_0t7
private theorem n2408_0_0j8 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2408_0_0v (by simp) n2408_0_0t8
private theorem n2408_0_0j9 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2408_0_0v (by simp) n2408_0_0t9
private theorem n2408_0_0j4 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2408_valid endpointValue2409_valid endpointPass2408_4
private theorem n2408_0_0j10 : SpanFeatureComponent (atomOwner ⟨2408,by decide⟩) 123 (⟨16238901,26214400,by decide,by decide⟩ : ℚ) (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2408_valid endpointValue2409_valid endpointPass2408_10
theorem atomReplay2408 : Numerics.SpanFeatureBounds (atomOwner ⟨2408,by decide⟩) (atomSpan ⟨2408,by decide⟩) (atomLeft ⟨2408,by decide⟩) (atomRight ⟨2408,by decide⟩) := by
  have hs : atomSpan ⟨2408,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2408,by decide⟩ = (⟨16238901,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2408,by decide⟩ = (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2408_0_0j0
  · exact n2408_0_0j1
  · exact n2408_0_0j2
  · exact n2408_0_0j3
  · exact n2408_0_0j4
  · exact n2408_0_0j5
  · exact n2408_0_0j6
  · exact n2408_0_0j7
  · exact n2408_0_0j8
  · exact n2408_0_0j9
  · exact n2408_0_0j10
private theorem n2409_0_0j0 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2409_0_0v (by simp) n2409_0_0t0
private theorem n2409_0_0j1 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2409_0_0v (by simp) n2409_0_0t1
private theorem n2409_0_0j2 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2409_0_0v (by simp) n2409_0_0t2
private theorem n2409_0_0j3 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2409_0_0v (by simp) n2409_0_0t3
private theorem n2409_0_0j5 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2409_0_0v (by simp) n2409_0_0t5
private theorem n2409_0_0j6 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2409_0_0v (fun _ => activeSpan123) n2409_0_0t6
private theorem n2409_0_0j7 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2409_0_0v (by simp) n2409_0_0t7
private theorem n2409_0_0j8 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2409_0_0v (by simp) n2409_0_0t8
private theorem n2409_0_0j9 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2409_0_0v (by simp) n2409_0_0t9
private theorem n2409_0_0j4 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2409_valid endpointValue2410_valid endpointPass2409_4
private theorem n2409_0_0j10 : SpanFeatureComponent (atomOwner ⟨2409,by decide⟩) 123 (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) (⟨54808507,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2409_valid endpointValue2410_valid endpointPass2409_10
theorem atomReplay2409 : Numerics.SpanFeatureBounds (atomOwner ⟨2409,by decide⟩) (atomSpan ⟨2409,by decide⟩) (atomLeft ⟨2409,by decide⟩) (atomRight ⟨2409,by decide⟩) := by
  have hs : atomSpan ⟨2409,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2409,by decide⟩ = (⟨3507673877,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2409,by decide⟩ = (⟨54808507,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2409_0_0j0
  · exact n2409_0_0j1
  · exact n2409_0_0j2
  · exact n2409_0_0j3
  · exact n2409_0_0j4
  · exact n2409_0_0j5
  · exact n2409_0_0j6
  · exact n2409_0_0j7
  · exact n2409_0_0j8
  · exact n2409_0_0j9
  · exact n2409_0_0j10
private theorem n2410_0_0j0 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2410_0_0v (by simp) n2410_0_0t0
private theorem n2410_0_0j1 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2410_0_0v (by simp) n2410_0_0t1
private theorem n2410_0_0j2 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2410_0_0v (by simp) n2410_0_0t2
private theorem n2410_0_0j3 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2410_0_0v (by simp) n2410_0_0t3
private theorem n2410_0_0j5 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2410_0_0v (by simp) n2410_0_0t5
private theorem n2410_0_0j6 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2410_0_0v (fun _ => activeSpan123) n2410_0_0t6
private theorem n2410_0_0j7 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2410_0_0v (by simp) n2410_0_0t7
private theorem n2410_0_0j8 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2410_0_0v (by simp) n2410_0_0t8
private theorem n2410_0_0j9 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2410_0_0v (by simp) n2410_0_0t9
private theorem n2410_0_0j4 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2410_valid endpointValue2411_valid endpointPass2410_4
private theorem n2410_0_0j10 : SpanFeatureComponent (atomOwner ⟨2410,by decide⟩) 123 (⟨54808507,88473600,by decide,by decide⟩ : ℚ) (⟨129919049,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2410_valid endpointValue2411_valid endpointPass2410_10
theorem atomReplay2410 : Numerics.SpanFeatureBounds (atomOwner ⟨2410,by decide⟩) (atomSpan ⟨2410,by decide⟩) (atomLeft ⟨2410,by decide⟩) (atomRight ⟨2410,by decide⟩) := by
  have hs : atomSpan ⟨2410,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2410,by decide⟩ = (⟨54808507,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2410,by decide⟩ = (⟨129919049,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2410_0_0j0
  · exact n2410_0_0j1
  · exact n2410_0_0j2
  · exact n2410_0_0j3
  · exact n2410_0_0j4
  · exact n2410_0_0j5
  · exact n2410_0_0j6
  · exact n2410_0_0j7
  · exact n2410_0_0j8
  · exact n2410_0_0j9
  · exact n2410_0_0j10
private theorem n2411_0_0j0 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2411_0_0v (by simp) n2411_0_0t0
private theorem n2411_0_0j1 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2411_0_0v (by simp) n2411_0_0t1
private theorem n2411_0_0j2 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2411_0_0v (by simp) n2411_0_0t2
private theorem n2411_0_0j3 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2411_0_0v (by simp) n2411_0_0t3
private theorem n2411_0_0j5 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2411_0_0v (by simp) n2411_0_0t5
private theorem n2411_0_0j6 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2411_0_0v (fun _ => activeSpan123) n2411_0_0t6
private theorem n2411_0_0j7 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2411_0_0v (by simp) n2411_0_0t7
private theorem n2411_0_0j8 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2411_0_0v (by simp) n2411_0_0t8
private theorem n2411_0_0j9 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2411_0_0v (by simp) n2411_0_0t9
private theorem n2411_0_0j4 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2411_valid endpointValue2412_valid endpointPass2411_4
private theorem n2411_0_0j10 : SpanFeatureComponent (atomOwner ⟨2411,by decide⟩) 123 (⟨129919049,209715200,by decide,by decide⟩ : ℚ) (⟨438485437,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2411_valid endpointValue2412_valid endpointPass2411_10
theorem atomReplay2411 : Numerics.SpanFeatureBounds (atomOwner ⟨2411,by decide⟩) (atomSpan ⟨2411,by decide⟩) (atomLeft ⟨2411,by decide⟩) (atomRight ⟨2411,by decide⟩) := by
  have hs : atomSpan ⟨2411,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2411,by decide⟩ = (⟨129919049,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2411,by decide⟩ = (⟨438485437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2411_0_0j0
  · exact n2411_0_0j1
  · exact n2411_0_0j2
  · exact n2411_0_0j3
  · exact n2411_0_0j4
  · exact n2411_0_0j5
  · exact n2411_0_0j6
  · exact n2411_0_0j7
  · exact n2411_0_0j8
  · exact n2411_0_0j9
  · exact n2411_0_0j10
private theorem n2412_0_0j0 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2412_0_0v (by simp) n2412_0_0t0
private theorem n2412_0_0j1 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2412_0_0v (by simp) n2412_0_0t1
private theorem n2412_0_0j2 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2412_0_0v (by simp) n2412_0_0t2
private theorem n2412_0_0j3 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2412_0_0v (by simp) n2412_0_0t3
private theorem n2412_0_0j5 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2412_0_0v (by simp) n2412_0_0t5
private theorem n2412_0_0j6 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2412_0_0v (fun _ => activeSpan123) n2412_0_0t6
private theorem n2412_0_0j7 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2412_0_0v (by simp) n2412_0_0t7
private theorem n2412_0_0j8 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2412_0_0v (by simp) n2412_0_0t8
private theorem n2412_0_0j9 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2412_0_0v (by simp) n2412_0_0t9
private theorem n2412_0_0j4 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2412_valid endpointValue2413_valid endpointPass2412_4
private theorem n2412_0_0j10 : SpanFeatureComponent (atomOwner ⟨2412,by decide⟩) 123 (⟨438485437,707788800,by decide,by decide⟩ : ℚ) (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2412_valid endpointValue2413_valid endpointPass2412_10
theorem atomReplay2412 : Numerics.SpanFeatureBounds (atomOwner ⟨2412,by decide⟩) (atomSpan ⟨2412,by decide⟩) (atomLeft ⟨2412,by decide⟩) (atomRight ⟨2412,by decide⟩) := by
  have hs : atomSpan ⟨2412,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2412,by decide⟩ = (⟨438485437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2412,by decide⟩ = (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2412_0_0j0
  · exact n2412_0_0j1
  · exact n2412_0_0j2
  · exact n2412_0_0j3
  · exact n2412_0_0j4
  · exact n2412_0_0j5
  · exact n2412_0_0j6
  · exact n2412_0_0j7
  · exact n2412_0_0j8
  · exact n2412_0_0j9
  · exact n2412_0_0j10
private theorem n2413_0_0j0 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2413_0_0v (by simp) n2413_0_0t0
private theorem n2413_0_0j1 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2413_0_0v (by simp) n2413_0_0t1
private theorem n2413_0_0j2 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2413_0_0v (by simp) n2413_0_0t2
private theorem n2413_0_0j3 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2413_0_0v (by simp) n2413_0_0t3
private theorem n2413_0_0j5 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2413_0_0v (by simp) n2413_0_0t5
private theorem n2413_0_0j6 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2413_0_0v (fun _ => activeSpan123) n2413_0_0t6
private theorem n2413_0_0j7 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2413_0_0v (by simp) n2413_0_0t7
private theorem n2413_0_0j8 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2413_0_0v (by simp) n2413_0_0t8
private theorem n2413_0_0j9 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2413_0_0v (by simp) n2413_0_0t9
private theorem n2413_0_0j4 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2413_valid endpointValue2414_valid endpointPass2413_4
private theorem n2413_0_0j10 : SpanFeatureComponent (atomOwner ⟨2413,by decide⟩) 123 (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) (⟨253763,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2413_valid endpointValue2414_valid endpointPass2413_10
theorem atomReplay2413 : Numerics.SpanFeatureBounds (atomOwner ⟨2413,by decide⟩) (atomSpan ⟨2413,by decide⟩) (atomLeft ⟨2413,by decide⟩) (atomRight ⟨2413,by decide⟩) := by
  have hs : atomSpan ⟨2413,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2413,by decide⟩ = (⟨3507951961,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2413,by decide⟩ = (⟨253763,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2413_0_0j0
  · exact n2413_0_0j1
  · exact n2413_0_0j2
  · exact n2413_0_0j3
  · exact n2413_0_0j4
  · exact n2413_0_0j5
  · exact n2413_0_0j6
  · exact n2413_0_0j7
  · exact n2413_0_0j8
  · exact n2413_0_0j9
  · exact n2413_0_0j10
private theorem n2414_0_0j0 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2414_0_0v (by simp) n2414_0_0t0
private theorem n2414_0_0j1 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2414_0_0v (by simp) n2414_0_0t1
private theorem n2414_0_0j2 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2414_0_0v (by simp) n2414_0_0t2
private theorem n2414_0_0j3 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2414_0_0v (by simp) n2414_0_0t3
private theorem n2414_0_0j5 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2414_0_0v (by simp) n2414_0_0t5
private theorem n2414_0_0j6 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2414_0_0v (fun _ => activeSpan123) n2414_0_0t6
private theorem n2414_0_0j7 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2414_0_0v (by simp) n2414_0_0t7
private theorem n2414_0_0j8 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2414_0_0v (by simp) n2414_0_0t8
private theorem n2414_0_0j9 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2414_0_0v (by simp) n2414_0_0t9
private theorem n2414_0_0j4 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2414_valid endpointValue2415_valid endpointPass2414_4
private theorem n2414_0_0j10 : SpanFeatureComponent (atomOwner ⟨2414,by decide⟩) 123 (⟨253763,409600,by decide,by decide⟩ : ℚ) (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2414_valid endpointValue2415_valid endpointPass2414_10
theorem atomReplay2414 : Numerics.SpanFeatureBounds (atomOwner ⟨2414,by decide⟩) (atomSpan ⟨2414,by decide⟩) (atomLeft ⟨2414,by decide⟩) (atomRight ⟨2414,by decide⟩) := by
  have hs : atomSpan ⟨2414,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2414,by decide⟩ = (⟨253763,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2414,by decide⟩ = (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2414_0_0j0
  · exact n2414_0_0j1
  · exact n2414_0_0j2
  · exact n2414_0_0j3
  · exact n2414_0_0j4
  · exact n2414_0_0j5
  · exact n2414_0_0j6
  · exact n2414_0_0j7
  · exact n2414_0_0j8
  · exact n2414_0_0j9
  · exact n2414_0_0j10
private theorem n2415_0_0j0 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2415_0_0v (by simp) n2415_0_0t0
private theorem n2415_0_0j1 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2415_0_0v (by simp) n2415_0_0t1
private theorem n2415_0_0j2 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2415_0_0v (by simp) n2415_0_0t2
private theorem n2415_0_0j3 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2415_0_0v (by simp) n2415_0_0t3
private theorem n2415_0_0j5 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2415_0_0v (by simp) n2415_0_0t5
private theorem n2415_0_0j6 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2415_0_0v (fun _ => activeSpan123) n2415_0_0t6
private theorem n2415_0_0j7 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2415_0_0v (by simp) n2415_0_0t7
private theorem n2415_0_0j8 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2415_0_0v (by simp) n2415_0_0t8
private theorem n2415_0_0j9 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2415_0_0v (by simp) n2415_0_0t9
private theorem n2415_0_0j4 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2415_valid endpointValue2416_valid endpointPass2415_4
private theorem n2415_0_0j10 : SpanFeatureComponent (atomOwner ⟨2415,by decide⟩) 123 (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) (⟨438519131,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2415_valid endpointValue2416_valid endpointPass2415_10
theorem atomReplay2415 : Numerics.SpanFeatureBounds (atomOwner ⟨2415,by decide⟩) (atomSpan ⟨2415,by decide⟩) (atomLeft ⟨2415,by decide⟩) (atomRight ⟨2415,by decide⟩) := by
  have hs : atomSpan ⟨2415,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2415,by decide⟩ = (⟨3508086743,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2415,by decide⟩ = (⟨438519131,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2415_0_0j0
  · exact n2415_0_0j1
  · exact n2415_0_0j2
  · exact n2415_0_0j3
  · exact n2415_0_0j4
  · exact n2415_0_0j5
  · exact n2415_0_0j6
  · exact n2415_0_0j7
  · exact n2415_0_0j8
  · exact n2415_0_0j9
  · exact n2415_0_0j10
private theorem n2416_0_0j0 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2416_0_0v (by simp) n2416_0_0t0
private theorem n2416_0_0j1 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2416_0_0v (by simp) n2416_0_0t1
private theorem n2416_0_0j2 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2416_0_0v (by simp) n2416_0_0t2
private theorem n2416_0_0j3 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2416_0_0v (by simp) n2416_0_0t3
private theorem n2416_0_0j5 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2416_0_0v (by simp) n2416_0_0t5
private theorem n2416_0_0j6 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2416_0_0v (fun _ => activeSpan123) n2416_0_0t6
private theorem n2416_0_0j7 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2416_0_0v (by simp) n2416_0_0t7
private theorem n2416_0_0j8 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2416_0_0v (by simp) n2416_0_0t8
private theorem n2416_0_0j9 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2416_0_0v (by simp) n2416_0_0t9
private theorem n2416_0_0j4 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2416_valid endpointValue2417_valid endpointPass2416_4
private theorem n2416_0_0j10 : SpanFeatureComponent (atomOwner ⟨2416,by decide⟩) 123 (⟨438519131,707788800,by decide,by decide⟩ : ℚ) (⟨129934023,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2416_valid endpointValue2417_valid endpointPass2416_10
theorem atomReplay2416 : Numerics.SpanFeatureBounds (atomOwner ⟨2416,by decide⟩) (atomSpan ⟨2416,by decide⟩) (atomLeft ⟨2416,by decide⟩) (atomRight ⟨2416,by decide⟩) := by
  have hs : atomSpan ⟨2416,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2416,by decide⟩ = (⟨438519131,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2416,by decide⟩ = (⟨129934023,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2416_0_0j0
  · exact n2416_0_0j1
  · exact n2416_0_0j2
  · exact n2416_0_0j3
  · exact n2416_0_0j4
  · exact n2416_0_0j5
  · exact n2416_0_0j6
  · exact n2416_0_0j7
  · exact n2416_0_0j8
  · exact n2416_0_0j9
  · exact n2416_0_0j10
private theorem n2417_0_0j0 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2417_0_0v (by simp) n2417_0_0t0
private theorem n2417_0_0j1 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2417_0_0v (by simp) n2417_0_0t1
private theorem n2417_0_0j2 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2417_0_0v (by simp) n2417_0_0t2
private theorem n2417_0_0j3 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2417_0_0v (by simp) n2417_0_0t3
private theorem n2417_0_0j5 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2417_0_0v (by simp) n2417_0_0t5
private theorem n2417_0_0j6 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2417_0_0v (fun _ => activeSpan123) n2417_0_0t6
private theorem n2417_0_0j7 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2417_0_0v (by simp) n2417_0_0t7
private theorem n2417_0_0j8 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2417_0_0v (by simp) n2417_0_0t8
private theorem n2417_0_0j9 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2417_0_0v (by simp) n2417_0_0t9
private theorem n2417_0_0j4 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2417_valid endpointValue2418_valid endpointPass2417_4
private theorem n2417_0_0j10 : SpanFeatureComponent (atomOwner ⟨2417,by decide⟩) 123 (⟨129934023,209715200,by decide,by decide⟩ : ℚ) (⟨54816929,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2417_valid endpointValue2418_valid endpointPass2417_10
theorem atomReplay2417 : Numerics.SpanFeatureBounds (atomOwner ⟨2417,by decide⟩) (atomSpan ⟨2417,by decide⟩) (atomLeft ⟨2417,by decide⟩) (atomRight ⟨2417,by decide⟩) := by
  have hs : atomSpan ⟨2417,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2417,by decide⟩ = (⟨129934023,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2417,by decide⟩ = (⟨54816929,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2417_0_0j0
  · exact n2417_0_0j1
  · exact n2417_0_0j2
  · exact n2417_0_0j3
  · exact n2417_0_0j4
  · exact n2417_0_0j5
  · exact n2417_0_0j6
  · exact n2417_0_0j7
  · exact n2417_0_0j8
  · exact n2417_0_0j9
  · exact n2417_0_0j10
private theorem n2418_0_0j0 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2418_0_0v (by simp) n2418_0_0t0
private theorem n2418_0_0j1 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2418_0_0v (by simp) n2418_0_0t1
private theorem n2418_0_0j2 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2418_0_0v (by simp) n2418_0_0t2
private theorem n2418_0_0j3 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2418_0_0v (by simp) n2418_0_0t3
private theorem n2418_0_0j5 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2418_0_0v (by simp) n2418_0_0t5
private theorem n2418_0_0j6 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2418_0_0v (fun _ => activeSpan123) n2418_0_0t6
private theorem n2418_0_0j7 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2418_0_0v (by simp) n2418_0_0t7
private theorem n2418_0_0j8 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2418_0_0v (by simp) n2418_0_0t8
private theorem n2418_0_0j9 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2418_0_0v (by simp) n2418_0_0t9
private theorem n2418_0_0j4 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2418_valid endpointValue2419_valid endpointPass2418_4
private theorem n2418_0_0j10 : SpanFeatureComponent (atomOwner ⟨2418,by decide⟩) 123 (⟨54816929,88473600,by decide,by decide⟩ : ℚ) (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2418_valid endpointValue2419_valid endpointPass2418_10
theorem atomReplay2418 : Numerics.SpanFeatureBounds (atomOwner ⟨2418,by decide⟩) (atomSpan ⟨2418,by decide⟩) (atomLeft ⟨2418,by decide⟩) (atomRight ⟨2418,by decide⟩) := by
  have hs : atomSpan ⟨2418,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2418,by decide⟩ = (⟨54816929,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2418,by decide⟩ = (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2418_0_0j0
  · exact n2418_0_0j1
  · exact n2418_0_0j2
  · exact n2418_0_0j3
  · exact n2418_0_0j4
  · exact n2418_0_0j5
  · exact n2418_0_0j6
  · exact n2418_0_0j7
  · exact n2418_0_0j8
  · exact n2418_0_0j9
  · exact n2418_0_0j10
private theorem n2419_0_0j0 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2419_0_0v (by simp) n2419_0_0t0
private theorem n2419_0_0j1 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2419_0_0v (by simp) n2419_0_0t1
private theorem n2419_0_0j2 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2419_0_0v (by simp) n2419_0_0t2
private theorem n2419_0_0j3 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2419_0_0v (by simp) n2419_0_0t3
private theorem n2419_0_0j5 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2419_0_0v (by simp) n2419_0_0t5
private theorem n2419_0_0j6 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2419_0_0v (fun _ => activeSpan123) n2419_0_0t6
private theorem n2419_0_0j7 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2419_0_0v (by simp) n2419_0_0t7
private theorem n2419_0_0j8 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2419_0_0v (by simp) n2419_0_0t8
private theorem n2419_0_0j9 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2419_0_0v (by simp) n2419_0_0t9
private theorem n2419_0_0j4 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2419_valid endpointValue2420_valid endpointPass2419_4
private theorem n2419_0_0j10 : SpanFeatureComponent (atomOwner ⟨2419,by decide⟩) 123 (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) (⟨16242643,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2419_valid endpointValue2420_valid endpointPass2419_10
theorem atomReplay2419 : Numerics.SpanFeatureBounds (atomOwner ⟨2419,by decide⟩) (atomSpan ⟨2419,by decide⟩) (atomLeft ⟨2419,by decide⟩) (atomRight ⟨2419,by decide⟩) := by
  have hs : atomSpan ⟨2419,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2419,by decide⟩ = (⟨3508347547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2419,by decide⟩ = (⟨16242643,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2419_0_0j0
  · exact n2419_0_0j1
  · exact n2419_0_0j2
  · exact n2419_0_0j3
  · exact n2419_0_0j4
  · exact n2419_0_0j5
  · exact n2419_0_0j6
  · exact n2419_0_0j7
  · exact n2419_0_0j8
  · exact n2419_0_0j9
  · exact n2419_0_0j10
private theorem n2420_0_0j0 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2420_0_0v (by simp) n2420_0_0t0
private theorem n2420_0_0j1 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2420_0_0v (by simp) n2420_0_0t1
private theorem n2420_0_0j2 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2420_0_0v (by simp) n2420_0_0t2
private theorem n2420_0_0j3 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2420_0_0v (by simp) n2420_0_0t3
private theorem n2420_0_0j5 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2420_0_0v (by simp) n2420_0_0t5
private theorem n2420_0_0j6 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2420_0_0v (fun _ => activeSpan123) n2420_0_0t6
private theorem n2420_0_0j7 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2420_0_0v (by simp) n2420_0_0t7
private theorem n2420_0_0j8 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2420_0_0v (by simp) n2420_0_0t8
private theorem n2420_0_0j9 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2420_0_0v (by simp) n2420_0_0t9
private theorem n2420_0_0j4 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2420_valid endpointValue2421_valid endpointPass2420_4
private theorem n2420_0_0j10 : SpanFeatureComponent (atomOwner ⟨2420,by decide⟩) 123 (⟨16242643,26214400,by decide,by decide⟩ : ℚ) (⟨1673,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2420_valid endpointValue2421_valid endpointPass2420_10
theorem atomReplay2420 : Numerics.SpanFeatureBounds (atomOwner ⟨2420,by decide⟩) (atomSpan ⟨2420,by decide⟩) (atomLeft ⟨2420,by decide⟩) (atomRight ⟨2420,by decide⟩) := by
  have hs : atomSpan ⟨2420,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2420,by decide⟩ = (⟨16242643,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2420,by decide⟩ = (⟨1673,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2420_0_0j0
  · exact n2420_0_0j1
  · exact n2420_0_0j2
  · exact n2420_0_0j3
  · exact n2420_0_0j4
  · exact n2420_0_0j5
  · exact n2420_0_0j6
  · exact n2420_0_0j7
  · exact n2420_0_0j8
  · exact n2420_0_0j9
  · exact n2420_0_0j10
private theorem n2421_0_0j0 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2421_0_0v (by simp) n2421_0_0t0
private theorem n2421_0_0j1 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2421_0_0v (by simp) n2421_0_0t1
private theorem n2421_0_0j2 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2421_0_0v (by simp) n2421_0_0t2
private theorem n2421_0_0j3 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2421_0_0v (by simp) n2421_0_0t3
private theorem n2421_0_0j5 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2421_0_0v (by simp) n2421_0_0t5
private theorem n2421_0_0j6 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2421_0_0v (fun _ => activeSpan123) n2421_0_0t6
private theorem n2421_0_0j7 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2421_0_0v (by simp) n2421_0_0t7
private theorem n2421_0_0j8 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2421_0_0v (by simp) n2421_0_0t8
private theorem n2421_0_0j9 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2421_0_0v (by simp) n2421_0_0t9
private theorem n2421_0_0j4 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2421_valid endpointValue2422_valid endpointPass2421_4
private theorem n2421_0_0j10 : SpanFeatureComponent (atomOwner ⟨2421,by decide⟩) 123 (⟨1673,2700,by decide,by decide⟩ : ℚ) (⟨438582079,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2421_valid endpointValue2422_valid endpointPass2421_10
theorem atomReplay2421 : Numerics.SpanFeatureBounds (atomOwner ⟨2421,by decide⟩) (atomSpan ⟨2421,by decide⟩) (atomLeft ⟨2421,by decide⟩) (atomRight ⟨2421,by decide⟩) := by
  have hs : atomSpan ⟨2421,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2421,by decide⟩ = (⟨1673,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2421,by decide⟩ = (⟨438582079,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2421_0_0j0
  · exact n2421_0_0j1
  · exact n2421_0_0j2
  · exact n2421_0_0j3
  · exact n2421_0_0j4
  · exact n2421_0_0j5
  · exact n2421_0_0j6
  · exact n2421_0_0j7
  · exact n2421_0_0j8
  · exact n2421_0_0j9
  · exact n2421_0_0j10
private theorem n2422_0_0j0 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2422_0_0v (by simp) n2422_0_0t0
private theorem n2422_0_0j1 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2422_0_0v (by simp) n2422_0_0t1
private theorem n2422_0_0j2 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2422_0_0v (by simp) n2422_0_0t2
private theorem n2422_0_0j3 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2422_0_0v (by simp) n2422_0_0t3
private theorem n2422_0_0j5 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2422_0_0v (by simp) n2422_0_0t5
private theorem n2422_0_0j6 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2422_0_0v (fun _ => activeSpan123) n2422_0_0t6
private theorem n2422_0_0j7 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2422_0_0v (by simp) n2422_0_0t7
private theorem n2422_0_0j8 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2422_0_0v (by simp) n2422_0_0t8
private theorem n2422_0_0j9 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2422_0_0v (by simp) n2422_0_0t9
private theorem n2422_0_0j4 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2422_valid endpointValue2423_valid endpointPass2422_4
private theorem n2422_0_0j10 : SpanFeatureComponent (atomOwner ⟨2422,by decide⟩) 123 (⟨438582079,707788800,by decide,by decide⟩ : ℚ) (⟨2030541,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2422_valid endpointValue2423_valid endpointPass2422_10
theorem atomReplay2422 : Numerics.SpanFeatureBounds (atomOwner ⟨2422,by decide⟩) (atomSpan ⟨2422,by decide⟩) (atomLeft ⟨2422,by decide⟩) (atomRight ⟨2422,by decide⟩) := by
  have hs : atomSpan ⟨2422,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2422,by decide⟩ = (⟨438582079,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2422,by decide⟩ = (⟨2030541,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2422_0_0j0
  · exact n2422_0_0j1
  · exact n2422_0_0j2
  · exact n2422_0_0j3
  · exact n2422_0_0j4
  · exact n2422_0_0j5
  · exact n2422_0_0j6
  · exact n2422_0_0j7
  · exact n2422_0_0j8
  · exact n2422_0_0j9
  · exact n2422_0_0j10
private theorem n2423_0_0j0 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2423_0_0v (by simp) n2423_0_0t0
private theorem n2423_0_0j1 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2423_0_0v (by simp) n2423_0_0t1
private theorem n2423_0_0j2 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2423_0_0v (by simp) n2423_0_0t2
private theorem n2423_0_0j3 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2423_0_0v (by simp) n2423_0_0t3
private theorem n2423_0_0j5 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2423_0_0v (by simp) n2423_0_0t5
private theorem n2423_0_0j6 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2423_0_0v (fun _ => activeSpan123) n2423_0_0t6
private theorem n2423_0_0j7 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2423_0_0v (by simp) n2423_0_0t7
private theorem n2423_0_0j8 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2423_0_0v (by simp) n2423_0_0t8
private theorem n2423_0_0j9 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2423_0_0v (by simp) n2423_0_0t9
private theorem n2423_0_0j4 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2423_valid endpointValue2424_valid endpointPass2423_4
private theorem n2423_0_0j10 : SpanFeatureComponent (atomOwner ⟨2423,by decide⟩) 123 (⟨2030541,3276800,by decide,by decide⟩ : ℚ) (⟨438611237,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2423_valid endpointValue2424_valid endpointPass2423_10
theorem atomReplay2423 : Numerics.SpanFeatureBounds (atomOwner ⟨2423,by decide⟩) (atomSpan ⟨2423,by decide⟩) (atomLeft ⟨2423,by decide⟩) (atomRight ⟨2423,by decide⟩) := by
  have hs : atomSpan ⟨2423,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2423,by decide⟩ = (⟨2030541,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2423,by decide⟩ = (⟨438611237,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2423_0_0j0
  · exact n2423_0_0j1
  · exact n2423_0_0j2
  · exact n2423_0_0j3
  · exact n2423_0_0j4
  · exact n2423_0_0j5
  · exact n2423_0_0j6
  · exact n2423_0_0j7
  · exact n2423_0_0j8
  · exact n2423_0_0j9
  · exact n2423_0_0j10
private theorem n2424_0_0j0 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2424_0_0v (by simp) n2424_0_0t0
private theorem n2424_0_0j1 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2424_0_0v (by simp) n2424_0_0t1
private theorem n2424_0_0j2 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2424_0_0v (by simp) n2424_0_0t2
private theorem n2424_0_0j3 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2424_0_0v (by simp) n2424_0_0t3
private theorem n2424_0_0j5 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2424_0_0v (by simp) n2424_0_0t5
private theorem n2424_0_0j6 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2424_0_0v (fun _ => activeSpan123) n2424_0_0t6
private theorem n2424_0_0j7 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2424_0_0v (by simp) n2424_0_0t7
private theorem n2424_0_0j8 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2424_0_0v (by simp) n2424_0_0t8
private theorem n2424_0_0j9 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2424_0_0v (by simp) n2424_0_0t9
private theorem n2424_0_0j4 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2424_valid endpointValue2425_valid endpointPass2424_4
private theorem n2424_0_0j10 : SpanFeatureComponent (atomOwner ⟨2424,by decide⟩) 123 (⟨438611237,707788800,by decide,by decide⟩ : ℚ) (⟨6853519,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2424_valid endpointValue2425_valid endpointPass2424_10
theorem atomReplay2424 : Numerics.SpanFeatureBounds (atomOwner ⟨2424,by decide⟩) (atomSpan ⟨2424,by decide⟩) (atomLeft ⟨2424,by decide⟩) (atomRight ⟨2424,by decide⟩) := by
  have hs : atomSpan ⟨2424,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2424,by decide⟩ = (⟨438611237,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2424,by decide⟩ = (⟨6853519,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2424_0_0j0
  · exact n2424_0_0j1
  · exact n2424_0_0j2
  · exact n2424_0_0j3
  · exact n2424_0_0j4
  · exact n2424_0_0j5
  · exact n2424_0_0j6
  · exact n2424_0_0j7
  · exact n2424_0_0j8
  · exact n2424_0_0j9
  · exact n2424_0_0j10
private theorem n2425_0_0j0 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2425_0_0v (by simp) n2425_0_0t0
private theorem n2425_0_0j1 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2425_0_0v (by simp) n2425_0_0t1
private theorem n2425_0_0j2 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2425_0_0v (by simp) n2425_0_0t2
private theorem n2425_0_0j3 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2425_0_0v (by simp) n2425_0_0t3
private theorem n2425_0_0j5 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2425_0_0v (by simp) n2425_0_0t5
private theorem n2425_0_0j6 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2425_0_0v (fun _ => activeSpan123) n2425_0_0t6
private theorem n2425_0_0j7 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2425_0_0v (by simp) n2425_0_0t7
private theorem n2425_0_0j8 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2425_0_0v (by simp) n2425_0_0t8
private theorem n2425_0_0j9 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2425_0_0v (by simp) n2425_0_0t9
private theorem n2425_0_0j4 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2425_valid endpointValue2426_valid endpointPass2425_4
private theorem n2425_0_0j10 : SpanFeatureComponent (atomOwner ⟨2425,by decide⟩) 123 (⟨6853519,11059200,by decide,by decide⟩ : ℚ) (⟨16245881,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2425_valid endpointValue2426_valid endpointPass2425_10
theorem atomReplay2425 : Numerics.SpanFeatureBounds (atomOwner ⟨2425,by decide⟩) (atomSpan ⟨2425,by decide⟩) (atomLeft ⟨2425,by decide⟩) (atomRight ⟨2425,by decide⟩) := by
  have hs : atomSpan ⟨2425,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2425,by decide⟩ = (⟨6853519,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2425,by decide⟩ = (⟨16245881,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2425_0_0j0
  · exact n2425_0_0j1
  · exact n2425_0_0j2
  · exact n2425_0_0j3
  · exact n2425_0_0j4
  · exact n2425_0_0j5
  · exact n2425_0_0j6
  · exact n2425_0_0j7
  · exact n2425_0_0j8
  · exact n2425_0_0j9
  · exact n2425_0_0j10
private theorem n2426_0_0j0 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2426_0_0v (by simp) n2426_0_0t0
private theorem n2426_0_0j1 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2426_0_0v (by simp) n2426_0_0t1
private theorem n2426_0_0j2 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2426_0_0v (by simp) n2426_0_0t2
private theorem n2426_0_0j3 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2426_0_0v (by simp) n2426_0_0t3
private theorem n2426_0_0j5 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2426_0_0v (by simp) n2426_0_0t5
private theorem n2426_0_0j6 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2426_0_0v (fun _ => activeSpan123) n2426_0_0t6
private theorem n2426_0_0j7 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2426_0_0v (by simp) n2426_0_0t7
private theorem n2426_0_0j8 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2426_0_0v (by simp) n2426_0_0t8
private theorem n2426_0_0j9 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2426_0_0v (by simp) n2426_0_0t9
private theorem n2426_0_0j4 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2426_valid endpointValue2427_valid endpointPass2426_4
private theorem n2426_0_0j10 : SpanFeatureComponent (atomOwner ⟨2426,by decide⟩) 123 (⟨16245881,26214400,by decide,by decide⟩ : ℚ) (⟨54831493,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2426_valid endpointValue2427_valid endpointPass2426_10
theorem atomReplay2426 : Numerics.SpanFeatureBounds (atomOwner ⟨2426,by decide⟩) (atomSpan ⟨2426,by decide⟩) (atomLeft ⟨2426,by decide⟩) (atomRight ⟨2426,by decide⟩) := by
  have hs : atomSpan ⟨2426,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2426,by decide⟩ = (⟨16245881,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2426,by decide⟩ = (⟨54831493,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2426_0_0j0
  · exact n2426_0_0j1
  · exact n2426_0_0j2
  · exact n2426_0_0j3
  · exact n2426_0_0j4
  · exact n2426_0_0j5
  · exact n2426_0_0j6
  · exact n2426_0_0j7
  · exact n2426_0_0j8
  · exact n2426_0_0j9
  · exact n2426_0_0j10
private theorem n2427_0_0j0 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2427_0_0v (by simp) n2427_0_0t0
private theorem n2427_0_0j1 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2427_0_0v (by simp) n2427_0_0t1
private theorem n2427_0_0j2 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2427_0_0v (by simp) n2427_0_0t2
private theorem n2427_0_0j3 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2427_0_0v (by simp) n2427_0_0t3
private theorem n2427_0_0j5 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2427_0_0v (by simp) n2427_0_0t5
private theorem n2427_0_0j6 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2427_0_0v (fun _ => activeSpan123) n2427_0_0t6
private theorem n2427_0_0j7 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2427_0_0v (by simp) n2427_0_0t7
private theorem n2427_0_0j8 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2427_0_0v (by simp) n2427_0_0t8
private theorem n2427_0_0j9 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2427_0_0v (by simp) n2427_0_0t9
private theorem n2427_0_0j4 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2427_valid endpointValue2428_valid endpointPass2427_4
private theorem n2427_0_0j10 : SpanFeatureComponent (atomOwner ⟨2427,by decide⟩) 123 (⟨54831493,88473600,by decide,by decide⟩ : ℚ) (⟨438664681,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2427_valid endpointValue2428_valid endpointPass2427_10
theorem atomReplay2427 : Numerics.SpanFeatureBounds (atomOwner ⟨2427,by decide⟩) (atomSpan ⟨2427,by decide⟩) (atomLeft ⟨2427,by decide⟩) (atomRight ⟨2427,by decide⟩) := by
  have hs : atomSpan ⟨2427,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2427,by decide⟩ = (⟨54831493,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2427,by decide⟩ = (⟨438664681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2427_0_0j0
  · exact n2427_0_0j1
  · exact n2427_0_0j2
  · exact n2427_0_0j3
  · exact n2427_0_0j4
  · exact n2427_0_0j5
  · exact n2427_0_0j6
  · exact n2427_0_0j7
  · exact n2427_0_0j8
  · exact n2427_0_0j9
  · exact n2427_0_0j10
private theorem n2428_0_0j0 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2428_0_0v (by simp) n2428_0_0t0
private theorem n2428_0_0j1 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2428_0_0v (by simp) n2428_0_0t1
private theorem n2428_0_0j2 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2428_0_0v (by simp) n2428_0_0t2
private theorem n2428_0_0j3 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2428_0_0v (by simp) n2428_0_0t3
private theorem n2428_0_0j5 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2428_0_0v (by simp) n2428_0_0t5
private theorem n2428_0_0j6 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2428_0_0v (fun _ => activeSpan123) n2428_0_0t6
private theorem n2428_0_0j7 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2428_0_0v (by simp) n2428_0_0t7
private theorem n2428_0_0j8 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2428_0_0v (by simp) n2428_0_0t8
private theorem n2428_0_0j9 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2428_0_0v (by simp) n2428_0_0t9
private theorem n2428_0_0j4 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2428_valid endpointValue2429_valid endpointPass2428_4
private theorem n2428_0_0j10 : SpanFeatureComponent (atomOwner ⟨2428,by decide⟩) 123 (⟨438664681,707788800,by decide,by decide⟩ : ℚ) (⟨31733,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2428_valid endpointValue2429_valid endpointPass2428_10
theorem atomReplay2428 : Numerics.SpanFeatureBounds (atomOwner ⟨2428,by decide⟩) (atomSpan ⟨2428,by decide⟩) (atomLeft ⟨2428,by decide⟩) (atomRight ⟨2428,by decide⟩) := by
  have hs : atomSpan ⟨2428,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2428,by decide⟩ = (⟨438664681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2428,by decide⟩ = (⟨31733,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2428_0_0j0
  · exact n2428_0_0j1
  · exact n2428_0_0j2
  · exact n2428_0_0j3
  · exact n2428_0_0j4
  · exact n2428_0_0j5
  · exact n2428_0_0j6
  · exact n2428_0_0j7
  · exact n2428_0_0j8
  · exact n2428_0_0j9
  · exact n2428_0_0j10
private theorem n2429_0_0j0 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2429_0_0v (by simp) n2429_0_0t0
private theorem n2429_0_0j1 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2429_0_0v (by simp) n2429_0_0t1
private theorem n2429_0_0j2 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2429_0_0v (by simp) n2429_0_0t2
private theorem n2429_0_0j3 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2429_0_0v (by simp) n2429_0_0t3
private theorem n2429_0_0j5 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2429_0_0v (by simp) n2429_0_0t5
private theorem n2429_0_0j6 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2429_0_0v (fun _ => activeSpan123) n2429_0_0t6
private theorem n2429_0_0j7 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2429_0_0v (by simp) n2429_0_0t7
private theorem n2429_0_0j8 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2429_0_0v (by simp) n2429_0_0t8
private theorem n2429_0_0j9 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2429_0_0v (by simp) n2429_0_0t9
private theorem n2429_0_0j4 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2429_valid endpointValue2430_valid endpointPass2429_4
private theorem n2429_0_0j10 : SpanFeatureComponent (atomOwner ⟨2429,by decide⟩) 123 (⟨31733,51200,by decide,by decide⟩ : ℚ) (⟨438688871,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2429_valid endpointValue2430_valid endpointPass2429_10
theorem atomReplay2429 : Numerics.SpanFeatureBounds (atomOwner ⟨2429,by decide⟩) (atomSpan ⟨2429,by decide⟩) (atomLeft ⟨2429,by decide⟩) (atomRight ⟨2429,by decide⟩) := by
  have hs : atomSpan ⟨2429,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2429,by decide⟩ = (⟨31733,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2429,by decide⟩ = (⟨438688871,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2429_0_0j0
  · exact n2429_0_0j1
  · exact n2429_0_0j2
  · exact n2429_0_0j3
  · exact n2429_0_0j4
  · exact n2429_0_0j5
  · exact n2429_0_0j6
  · exact n2429_0_0j7
  · exact n2429_0_0j8
  · exact n2429_0_0j9
  · exact n2429_0_0j10
private theorem n2430_0_0j0 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2430_0_0v (by simp) n2430_0_0t0
private theorem n2430_0_0j1 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2430_0_0v (by simp) n2430_0_0t1
private theorem n2430_0_0j2 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2430_0_0v (by simp) n2430_0_0t2
private theorem n2430_0_0j3 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2430_0_0v (by simp) n2430_0_0t3
private theorem n2430_0_0j5 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2430_0_0v (by simp) n2430_0_0t5
private theorem n2430_0_0j6 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2430_0_0v (fun _ => activeSpan123) n2430_0_0t6
private theorem n2430_0_0j7 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2430_0_0v (by simp) n2430_0_0t7
private theorem n2430_0_0j8 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2430_0_0v (by simp) n2430_0_0t8
private theorem n2430_0_0j9 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2430_0_0v (by simp) n2430_0_0t9
private theorem n2430_0_0j4 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2430_valid endpointValue2431_valid endpointPass2430_4
private theorem n2430_0_0j10 : SpanFeatureComponent (atomOwner ⟨2430,by decide⟩) 123 (⟨438688871,707788800,by decide,by decide⟩ : ℚ) (⟨54837539,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2430_valid endpointValue2431_valid endpointPass2430_10
theorem atomReplay2430 : Numerics.SpanFeatureBounds (atomOwner ⟨2430,by decide⟩) (atomSpan ⟨2430,by decide⟩) (atomLeft ⟨2430,by decide⟩) (atomRight ⟨2430,by decide⟩) := by
  have hs : atomSpan ⟨2430,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2430,by decide⟩ = (⟨438688871,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2430,by decide⟩ = (⟨54837539,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2430_0_0j0
  · exact n2430_0_0j1
  · exact n2430_0_0j2
  · exact n2430_0_0j3
  · exact n2430_0_0j4
  · exact n2430_0_0j5
  · exact n2430_0_0j6
  · exact n2430_0_0j7
  · exact n2430_0_0j8
  · exact n2430_0_0j9
  · exact n2430_0_0j10
private theorem n2431_0_0j0 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2431_0_0v (by simp) n2431_0_0t0
private theorem n2431_0_0j1 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2431_0_0v (by simp) n2431_0_0t1
private theorem n2431_0_0j2 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2431_0_0v (by simp) n2431_0_0t2
private theorem n2431_0_0j3 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2431_0_0v (by simp) n2431_0_0t3
private theorem n2431_0_0j5 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2431_0_0v (by simp) n2431_0_0t5
private theorem n2431_0_0j6 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2431_0_0v (fun _ => activeSpan123) n2431_0_0t6
private theorem n2431_0_0j7 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2431_0_0v (by simp) n2431_0_0t7
private theorem n2431_0_0j8 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2431_0_0v (by simp) n2431_0_0t8
private theorem n2431_0_0j9 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2431_0_0v (by simp) n2431_0_0t9
private theorem n2431_0_0j4 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2431_valid endpointValue2432_valid endpointPass2431_4
private theorem n2431_0_0j10 : SpanFeatureComponent (atomOwner ⟨2431,by decide⟩) 123 (⟨54837539,88473600,by decide,by decide⟩ : ℚ) (⟨16248567,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2431_valid endpointValue2432_valid endpointPass2431_10
theorem atomReplay2431 : Numerics.SpanFeatureBounds (atomOwner ⟨2431,by decide⟩) (atomSpan ⟨2431,by decide⟩) (atomLeft ⟨2431,by decide⟩) (atomRight ⟨2431,by decide⟩) := by
  have hs : atomSpan ⟨2431,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2431,by decide⟩ = (⟨54837539,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2431,by decide⟩ = (⟨16248567,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2431_0_0j0
  · exact n2431_0_0j1
  · exact n2431_0_0j2
  · exact n2431_0_0j3
  · exact n2431_0_0j4
  · exact n2431_0_0j5
  · exact n2431_0_0j6
  · exact n2431_0_0j7
  · exact n2431_0_0j8
  · exact n2431_0_0j9
  · exact n2431_0_0j10

theorem replayPart75 : CoversIndices AtomReplayed 2400 2432 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2400 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2400
  · intro h
    exact atomReplay2401
  · intro h
    exact atomReplay2402
  · intro h
    exact atomReplay2403
  · intro h
    exact atomReplay2404
  · intro h
    exact atomReplay2405
  · intro h
    exact atomReplay2406
  · intro h
    exact atomReplay2407
  · intro h
    exact atomReplay2408
  · intro h
    exact atomReplay2409
  · intro h
    exact atomReplay2410
  · intro h
    exact atomReplay2411
  · intro h
    exact atomReplay2412
  · intro h
    exact atomReplay2413
  · intro h
    exact atomReplay2414
  · intro h
    exact atomReplay2415
  · intro h
    exact atomReplay2416
  · intro h
    exact atomReplay2417
  · intro h
    exact atomReplay2418
  · intro h
    exact atomReplay2419
  · intro h
    exact atomReplay2420
  · intro h
    exact atomReplay2421
  · intro h
    exact atomReplay2422
  · intro h
    exact atomReplay2423
  · intro h
    exact atomReplay2424
  · intro h
    exact atomReplay2425
  · intro h
    exact atomReplay2426
  · intro h
    exact atomReplay2427
  · intro h
    exact atomReplay2428
  · intro h
    exact atomReplay2429
  · intro h
    exact atomReplay2430
  · intro h
    exact atomReplay2431
end Frankl.CertificateFeature
