import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part114
import Frankl.CertificateFeatureReplay.Part112
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3648_0_0j0 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3648_0_0v (by simp) n3648_0_0t0
private theorem n3648_0_0j1 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3648_0_0v (by simp) n3648_0_0t1
private theorem n3648_0_0j2 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3648_0_0v (by simp) n3648_0_0t2
private theorem n3648_0_0j3 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3648_0_0v (by simp) n3648_0_0t3
private theorem n3648_0_0j5 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3648_0_0v (by simp) n3648_0_0t5
private theorem n3648_0_0j6 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3648_0_0v (fun _ => activeSpan126) n3648_0_0t6
private theorem n3648_0_0j7 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3648_0_0v (by simp) n3648_0_0t7
private theorem n3648_0_0j8 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3648_0_0v (by simp) n3648_0_0t8
private theorem n3648_0_0j9 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3648_0_0v (by simp) n3648_0_0t9
private theorem n3648_0_0j4 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3648_valid endpointValue3649_valid endpointPass3648_4
private theorem n3648_0_0j10 : SpanFeatureComponent (atomOwner ⟨3648,by decide⟩) 126 (⟨132183029,209715200,by decide,by decide⟩ : ℚ) (⟨446124763,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3648_valid endpointValue3649_valid endpointPass3648_10
theorem atomReplay3648 : Numerics.SpanFeatureBounds (atomOwner ⟨3648,by decide⟩) (atomSpan ⟨3648,by decide⟩) (atomLeft ⟨3648,by decide⟩) (atomRight ⟨3648,by decide⟩) := by
  have hs : atomSpan ⟨3648,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3648,by decide⟩ = (⟨132183029,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3648,by decide⟩ = (⟨446124763,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3648_0_0j0
  · exact n3648_0_0j1
  · exact n3648_0_0j2
  · exact n3648_0_0j3
  · exact n3648_0_0j4
  · exact n3648_0_0j5
  · exact n3648_0_0j6
  · exact n3648_0_0j7
  · exact n3648_0_0j8
  · exact n3648_0_0j9
  · exact n3648_0_0j10
private theorem n3649_0_0j0 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3649_0_0v (by simp) n3649_0_0t0
private theorem n3649_0_0j1 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3649_0_0v (by simp) n3649_0_0t1
private theorem n3649_0_0j2 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3649_0_0v (by simp) n3649_0_0t2
private theorem n3649_0_0j3 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3649_0_0v (by simp) n3649_0_0t3
private theorem n3649_0_0j5 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3649_0_0v (by simp) n3649_0_0t5
private theorem n3649_0_0j6 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3649_0_0v (fun _ => activeSpan126) n3649_0_0t6
private theorem n3649_0_0j7 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3649_0_0v (by simp) n3649_0_0t7
private theorem n3649_0_0j8 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3649_0_0v (by simp) n3649_0_0t8
private theorem n3649_0_0j9 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3649_0_0v (by simp) n3649_0_0t9
private theorem n3649_0_0j4 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3649_valid endpointValue3650_valid endpointPass3649_4
private theorem n3649_0_0j10 : SpanFeatureComponent (atomOwner ⟨3649,by decide⟩) 126 (⟨446124763,707788800,by decide,by decide⟩ : ℚ) (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3649_valid endpointValue3650_valid endpointPass3649_10
theorem atomReplay3649 : Numerics.SpanFeatureBounds (atomOwner ⟨3649,by decide⟩) (atomSpan ⟨3649,by decide⟩) (atomLeft ⟨3649,by decide⟩) (atomRight ⟨3649,by decide⟩) := by
  have hs : atomSpan ⟨3649,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3649,by decide⟩ = (⟨446124763,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3649,by decide⟩ = (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3649_0_0j0
  · exact n3649_0_0j1
  · exact n3649_0_0j2
  · exact n3649_0_0j3
  · exact n3649_0_0j4
  · exact n3649_0_0j5
  · exact n3649_0_0j6
  · exact n3649_0_0j7
  · exact n3649_0_0j8
  · exact n3649_0_0j9
  · exact n3649_0_0j10
private theorem n3650_0_0j0 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3650_0_0v (by simp) n3650_0_0t0
private theorem n3650_0_0j1 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3650_0_0v (by simp) n3650_0_0t1
private theorem n3650_0_0j2 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3650_0_0v (by simp) n3650_0_0t2
private theorem n3650_0_0j3 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3650_0_0v (by simp) n3650_0_0t3
private theorem n3650_0_0j5 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3650_0_0v (by simp) n3650_0_0t5
private theorem n3650_0_0j6 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3650_0_0v (fun _ => activeSpan126) n3650_0_0t6
private theorem n3650_0_0j7 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3650_0_0v (by simp) n3650_0_0t7
private theorem n3650_0_0j8 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3650_0_0v (by simp) n3650_0_0t8
private theorem n3650_0_0j9 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3650_0_0v (by simp) n3650_0_0t9
private theorem n3650_0_0j4 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3650_valid endpointValue3651_valid endpointPass3650_4
private theorem n3650_0_0j10 : SpanFeatureComponent (atomOwner ⟨3650,by decide⟩) 126 (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) (⟨2065459,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3650_valid endpointValue3651_valid endpointPass3650_10
theorem atomReplay3650 : Numerics.SpanFeatureBounds (atomOwner ⟨3650,by decide⟩) (atomSpan ⟨3650,by decide⟩) (atomLeft ⟨3650,by decide⟩) (atomRight ⟨3650,by decide⟩) := by
  have hs : atomSpan ⟨3650,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3650,by decide⟩ = (⟨3569055229,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3650,by decide⟩ = (⟨2065459,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3650_0_0j0
  · exact n3650_0_0j1
  · exact n3650_0_0j2
  · exact n3650_0_0j3
  · exact n3650_0_0j4
  · exact n3650_0_0j5
  · exact n3650_0_0j6
  · exact n3650_0_0j7
  · exact n3650_0_0j8
  · exact n3650_0_0j9
  · exact n3650_0_0j10
private theorem n3651_0_0j0 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3651_0_0v (by simp) n3651_0_0t0
private theorem n3651_0_0j1 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3651_0_0v (by simp) n3651_0_0t1
private theorem n3651_0_0j2 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3651_0_0v (by simp) n3651_0_0t2
private theorem n3651_0_0j3 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3651_0_0v (by simp) n3651_0_0t3
private theorem n3651_0_0j5 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3651_0_0v (by simp) n3651_0_0t5
private theorem n3651_0_0j6 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3651_0_0v (fun _ => activeSpan126) n3651_0_0t6
private theorem n3651_0_0j7 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3651_0_0v (by simp) n3651_0_0t7
private theorem n3651_0_0j8 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3651_0_0v (by simp) n3651_0_0t8
private theorem n3651_0_0j9 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3651_0_0v (by simp) n3651_0_0t9
private theorem n3651_0_0j4 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3651_valid endpointValue3652_valid endpointPass3651_4
private theorem n3651_0_0j10 : SpanFeatureComponent (atomOwner ⟨3651,by decide⟩) 126 (⟨2065459,3276800,by decide,by decide⟩ : ℚ) (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3651_valid endpointValue3652_valid endpointPass3651_10
theorem atomReplay3651 : Numerics.SpanFeatureBounds (atomOwner ⟨3651,by decide⟩) (atomSpan ⟨3651,by decide⟩) (atomLeft ⟨3651,by decide⟩) (atomRight ⟨3651,by decide⟩) := by
  have hs : atomSpan ⟨3651,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3651,by decide⟩ = (⟨2065459,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3651,by decide⟩ = (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3651_0_0j0
  · exact n3651_0_0j1
  · exact n3651_0_0j2
  · exact n3651_0_0j3
  · exact n3651_0_0j4
  · exact n3651_0_0j5
  · exact n3651_0_0j6
  · exact n3651_0_0j7
  · exact n3651_0_0j8
  · exact n3651_0_0j9
  · exact n3651_0_0j10
private theorem n3652_0_0j0 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3652_0_0v (by simp) n3652_0_0t0
private theorem n3652_0_0j1 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3652_0_0v (by simp) n3652_0_0t1
private theorem n3652_0_0j2 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3652_0_0v (by simp) n3652_0_0t2
private theorem n3652_0_0j3 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3652_0_0v (by simp) n3652_0_0t3
private theorem n3652_0_0j5 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3652_0_0v (by simp) n3652_0_0t5
private theorem n3652_0_0j6 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3652_0_0v (fun _ => activeSpan126) n3652_0_0t6
private theorem n3652_0_0j7 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3652_0_0v (by simp) n3652_0_0t7
private theorem n3652_0_0j8 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3652_0_0v (by simp) n3652_0_0t8
private theorem n3652_0_0j9 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3652_0_0v (by simp) n3652_0_0t9
private theorem n3652_0_0j4 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3652_valid endpointValue3653_valid endpointPass3652_4
private theorem n3652_0_0j10 : SpanFeatureComponent (atomOwner ⟨3652,by decide⟩) 126 (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) (⟨446153921,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3652_valid endpointValue3653_valid endpointPass3652_10
theorem atomReplay3652 : Numerics.SpanFeatureBounds (atomOwner ⟨3652,by decide⟩) (atomSpan ⟨3652,by decide⟩) (atomLeft ⟨3652,by decide⟩) (atomRight ⟨3652,by decide⟩) := by
  have hs : atomSpan ⟨3652,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3652,by decide⟩ = (⟨3569171867,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3652,by decide⟩ = (⟨446153921,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3652_0_0j0
  · exact n3652_0_0j1
  · exact n3652_0_0j2
  · exact n3652_0_0j3
  · exact n3652_0_0j4
  · exact n3652_0_0j5
  · exact n3652_0_0j6
  · exact n3652_0_0j7
  · exact n3652_0_0j8
  · exact n3652_0_0j9
  · exact n3652_0_0j10
private theorem n3653_0_0j0 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3653_0_0v (by simp) n3653_0_0t0
private theorem n3653_0_0j1 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3653_0_0v (by simp) n3653_0_0t1
private theorem n3653_0_0j2 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3653_0_0v (by simp) n3653_0_0t2
private theorem n3653_0_0j3 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3653_0_0v (by simp) n3653_0_0t3
private theorem n3653_0_0j5 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3653_0_0v (by simp) n3653_0_0t5
private theorem n3653_0_0j6 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3653_0_0v (fun _ => activeSpan126) n3653_0_0t6
private theorem n3653_0_0j7 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3653_0_0v (by simp) n3653_0_0t7
private theorem n3653_0_0j8 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3653_0_0v (by simp) n3653_0_0t8
private theorem n3653_0_0j9 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3653_0_0v (by simp) n3653_0_0t9
private theorem n3653_0_0j4 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3653_valid endpointValue3654_valid endpointPass3653_4
private theorem n3653_0_0j10 : SpanFeatureComponent (atomOwner ⟨3653,by decide⟩) 126 (⟨446153921,707788800,by decide,by decide⟩ : ℚ) (⟨132195987,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3653_valid endpointValue3654_valid endpointPass3653_10
theorem atomReplay3653 : Numerics.SpanFeatureBounds (atomOwner ⟨3653,by decide⟩) (atomSpan ⟨3653,by decide⟩) (atomLeft ⟨3653,by decide⟩) (atomRight ⟨3653,by decide⟩) := by
  have hs : atomSpan ⟨3653,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3653,by decide⟩ = (⟨446153921,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3653,by decide⟩ = (⟨132195987,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3653_0_0j0
  · exact n3653_0_0j1
  · exact n3653_0_0j2
  · exact n3653_0_0j3
  · exact n3653_0_0j4
  · exact n3653_0_0j5
  · exact n3653_0_0j6
  · exact n3653_0_0j7
  · exact n3653_0_0j8
  · exact n3653_0_0j9
  · exact n3653_0_0j10
private theorem n3654_0_0j0 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3654_0_0v (by simp) n3654_0_0t0
private theorem n3654_0_0j1 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3654_0_0v (by simp) n3654_0_0t1
private theorem n3654_0_0j2 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3654_0_0v (by simp) n3654_0_0t2
private theorem n3654_0_0j3 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3654_0_0v (by simp) n3654_0_0t3
private theorem n3654_0_0j5 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3654_0_0v (by simp) n3654_0_0t5
private theorem n3654_0_0j6 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3654_0_0v (fun _ => activeSpan126) n3654_0_0t6
private theorem n3654_0_0j7 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3654_0_0v (by simp) n3654_0_0t7
private theorem n3654_0_0j8 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3654_0_0v (by simp) n3654_0_0t8
private theorem n3654_0_0j9 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3654_0_0v (by simp) n3654_0_0t9
private theorem n3654_0_0j4 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3654_valid endpointValue3655_valid endpointPass3654_4
private theorem n3654_0_0j10 : SpanFeatureComponent (atomOwner ⟨3654,by decide⟩) 126 (⟨132195987,209715200,by decide,by decide⟩ : ℚ) (⟨851,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3654_valid endpointValue3655_valid endpointPass3654_10
theorem atomReplay3654 : Numerics.SpanFeatureBounds (atomOwner ⟨3654,by decide⟩) (atomSpan ⟨3654,by decide⟩) (atomLeft ⟨3654,by decide⟩) (atomRight ⟨3654,by decide⟩) := by
  have hs : atomSpan ⟨3654,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3654,by decide⟩ = (⟨132195987,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3654,by decide⟩ = (⟨851,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3654_0_0j0
  · exact n3654_0_0j1
  · exact n3654_0_0j2
  · exact n3654_0_0j3
  · exact n3654_0_0j4
  · exact n3654_0_0j5
  · exact n3654_0_0j6
  · exact n3654_0_0j7
  · exact n3654_0_0j8
  · exact n3654_0_0j9
  · exact n3654_0_0j10
private theorem n3655_0_0j0 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3655_0_0v (by simp) n3655_0_0t0
private theorem n3655_0_0j1 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3655_0_0v (by simp) n3655_0_0t1
private theorem n3655_0_0j2 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3655_0_0v (by simp) n3655_0_0t2
private theorem n3655_0_0j3 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3655_0_0v (by simp) n3655_0_0t3
private theorem n3655_0_0j5 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3655_0_0v (by simp) n3655_0_0t5
private theorem n3655_0_0j6 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3655_0_0v (fun _ => activeSpan126) n3655_0_0t6
private theorem n3655_0_0j7 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3655_0_0v (by simp) n3655_0_0t7
private theorem n3655_0_0j8 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3655_0_0v (by simp) n3655_0_0t8
private theorem n3655_0_0j9 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3655_0_0v (by simp) n3655_0_0t9
private theorem n3655_0_0j4 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3655_valid endpointValue3656_valid endpointPass3655_4
private theorem n3655_0_0j10 : SpanFeatureComponent (atomOwner ⟨3655,by decide⟩) 126 (⟨851,1350,by decide,by decide⟩ : ℚ) (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3655_valid endpointValue3656_valid endpointPass3655_10
theorem atomReplay3655 : Numerics.SpanFeatureBounds (atomOwner ⟨3655,by decide⟩) (atomSpan ⟨3655,by decide⟩) (atomLeft ⟨3655,by decide⟩) (atomRight ⟨3655,by decide⟩) := by
  have hs : atomSpan ⟨3655,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3655,by decide⟩ = (⟨851,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3655,by decide⟩ = (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3655_0_0j0
  · exact n3655_0_0j1
  · exact n3655_0_0j2
  · exact n3655_0_0j3
  · exact n3655_0_0j4
  · exact n3655_0_0j5
  · exact n3655_0_0j6
  · exact n3655_0_0j7
  · exact n3655_0_0j8
  · exact n3655_0_0j9
  · exact n3655_0_0j10
private theorem n3656_0_0j0 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3656_0_0v (by simp) n3656_0_0t0
private theorem n3656_0_0j1 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3656_0_0v (by simp) n3656_0_0t1
private theorem n3656_0_0j2 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3656_0_0v (by simp) n3656_0_0t2
private theorem n3656_0_0j3 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3656_0_0v (by simp) n3656_0_0t3
private theorem n3656_0_0j5 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3656_0_0v (by simp) n3656_0_0t5
private theorem n3656_0_0j6 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3656_0_0v (fun _ => activeSpan126) n3656_0_0t6
private theorem n3656_0_0j7 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3656_0_0v (by simp) n3656_0_0t7
private theorem n3656_0_0j8 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3656_0_0v (by simp) n3656_0_0t8
private theorem n3656_0_0j9 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3656_0_0v (by simp) n3656_0_0t9
private theorem n3656_0_0j4 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3656_valid endpointValue3657_valid endpointPass3656_4
private theorem n3656_0_0j10 : SpanFeatureComponent (atomOwner ⟨3656,by decide⟩) 126 (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) (⟨16525357,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3656_valid endpointValue3657_valid endpointPass3656_10
theorem atomReplay3656 : Numerics.SpanFeatureBounds (atomOwner ⟨3656,by decide⟩) (atomSpan ⟨3656,by decide⟩) (atomLeft ⟨3656,by decide⟩) (atomRight ⟨3656,by decide⟩) := by
  have hs : atomSpan ⟨3656,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3656,by decide⟩ = (⟨3569414527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3656,by decide⟩ = (⟨16525357,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3656_0_0j0
  · exact n3656_0_0j1
  · exact n3656_0_0j2
  · exact n3656_0_0j3
  · exact n3656_0_0j4
  · exact n3656_0_0j5
  · exact n3656_0_0j6
  · exact n3656_0_0j7
  · exact n3656_0_0j8
  · exact n3656_0_0j9
  · exact n3656_0_0j10
private theorem n3657_0_0j0 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3657_0_0v (by simp) n3657_0_0t0
private theorem n3657_0_0j1 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3657_0_0v (by simp) n3657_0_0t1
private theorem n3657_0_0j2 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3657_0_0v (by simp) n3657_0_0t2
private theorem n3657_0_0j3 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3657_0_0v (by simp) n3657_0_0t3
private theorem n3657_0_0j5 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3657_0_0v (by simp) n3657_0_0t5
private theorem n3657_0_0j6 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3657_0_0v (fun _ => activeSpan126) n3657_0_0t6
private theorem n3657_0_0j7 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3657_0_0v (by simp) n3657_0_0t7
private theorem n3657_0_0j8 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3657_0_0v (by simp) n3657_0_0t8
private theorem n3657_0_0j9 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3657_0_0v (by simp) n3657_0_0t9
private theorem n3657_0_0j4 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3657_valid endpointValue3658_valid endpointPass3657_4
private theorem n3657_0_0j10 : SpanFeatureComponent (atomOwner ⟨3657,by decide⟩) 126 (⟨16525357,26214400,by decide,by decide⟩ : ℚ) (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3657_valid endpointValue3658_valid endpointPass3657_10
theorem atomReplay3657 : Numerics.SpanFeatureBounds (atomOwner ⟨3657,by decide⟩) (atomSpan ⟨3657,by decide⟩) (atomLeft ⟨3657,by decide⟩) (atomRight ⟨3657,by decide⟩) := by
  have hs : atomSpan ⟨3657,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3657,by decide⟩ = (⟨16525357,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3657,by decide⟩ = (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3657_0_0j0
  · exact n3657_0_0j1
  · exact n3657_0_0j2
  · exact n3657_0_0j3
  · exact n3657_0_0j4
  · exact n3657_0_0j5
  · exact n3657_0_0j6
  · exact n3657_0_0j7
  · exact n3657_0_0j8
  · exact n3657_0_0j9
  · exact n3657_0_0j10
private theorem n3658_0_0j0 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3658_0_0v (by simp) n3658_0_0t0
private theorem n3658_0_0j1 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3658_0_0v (by simp) n3658_0_0t1
private theorem n3658_0_0j2 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3658_0_0v (by simp) n3658_0_0t2
private theorem n3658_0_0j3 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3658_0_0v (by simp) n3658_0_0t3
private theorem n3658_0_0j5 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3658_0_0v (by simp) n3658_0_0t5
private theorem n3658_0_0j6 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3658_0_0v (fun _ => activeSpan126) n3658_0_0t6
private theorem n3658_0_0j7 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3658_0_0v (by simp) n3658_0_0t7
private theorem n3658_0_0j8 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3658_0_0v (by simp) n3658_0_0t8
private theorem n3658_0_0j9 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3658_0_0v (by simp) n3658_0_0t9
private theorem n3658_0_0j4 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3658_valid endpointValue3659_valid endpointPass3658_4
private theorem n3658_0_0j10 : SpanFeatureComponent (atomOwner ⟨3658,by decide⟩) 126 (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) (⟨55775071,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3658_valid endpointValue3659_valid endpointPass3658_10
theorem atomReplay3658 : Numerics.SpanFeatureBounds (atomOwner ⟨3658,by decide⟩) (atomSpan ⟨3658,by decide⟩) (atomLeft ⟨3658,by decide⟩) (atomRight ⟨3658,by decide⟩) := by
  have hs : atomSpan ⟨3658,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3658,by decide⟩ = (⟨3569540453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3658,by decide⟩ = (⟨55775071,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3658_0_0j0
  · exact n3658_0_0j1
  · exact n3658_0_0j2
  · exact n3658_0_0j3
  · exact n3658_0_0j4
  · exact n3658_0_0j5
  · exact n3658_0_0j6
  · exact n3658_0_0j7
  · exact n3658_0_0j8
  · exact n3658_0_0j9
  · exact n3658_0_0j10
private theorem n3659_0_0j0 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3659_0_0v (by simp) n3659_0_0t0
private theorem n3659_0_0j1 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3659_0_0v (by simp) n3659_0_0t1
private theorem n3659_0_0j2 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3659_0_0v (by simp) n3659_0_0t2
private theorem n3659_0_0j3 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3659_0_0v (by simp) n3659_0_0t3
private theorem n3659_0_0j5 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3659_0_0v (by simp) n3659_0_0t5
private theorem n3659_0_0j6 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3659_0_0v (fun _ => activeSpan126) n3659_0_0t6
private theorem n3659_0_0j7 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3659_0_0v (by simp) n3659_0_0t7
private theorem n3659_0_0j8 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3659_0_0v (by simp) n3659_0_0t8
private theorem n3659_0_0j9 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3659_0_0v (by simp) n3659_0_0t9
private theorem n3659_0_0j4 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3659_valid endpointValue3660_valid endpointPass3659_4
private theorem n3659_0_0j10 : SpanFeatureComponent (atomOwner ⟨3659,by decide⟩) 126 (⟨55775071,88473600,by decide,by decide⟩ : ℚ) (⟨132209977,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3659_valid endpointValue3660_valid endpointPass3659_10
theorem atomReplay3659 : Numerics.SpanFeatureBounds (atomOwner ⟨3659,by decide⟩) (atomSpan ⟨3659,by decide⟩) (atomLeft ⟨3659,by decide⟩) (atomRight ⟨3659,by decide⟩) := by
  have hs : atomSpan ⟨3659,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3659,by decide⟩ = (⟨55775071,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3659,by decide⟩ = (⟨132209977,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3659_0_0j0
  · exact n3659_0_0j1
  · exact n3659_0_0j2
  · exact n3659_0_0j3
  · exact n3659_0_0j4
  · exact n3659_0_0j5
  · exact n3659_0_0j6
  · exact n3659_0_0j7
  · exact n3659_0_0j8
  · exact n3659_0_0j9
  · exact n3659_0_0j10
private theorem n3660_0_0j0 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3660_0_0v (by simp) n3660_0_0t0
private theorem n3660_0_0j1 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3660_0_0v (by simp) n3660_0_0t1
private theorem n3660_0_0j2 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3660_0_0v (by simp) n3660_0_0t2
private theorem n3660_0_0j3 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3660_0_0v (by simp) n3660_0_0t3
private theorem n3660_0_0j5 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3660_0_0v (by simp) n3660_0_0t5
private theorem n3660_0_0j6 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3660_0_0v (fun _ => activeSpan126) n3660_0_0t6
private theorem n3660_0_0j7 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3660_0_0v (by simp) n3660_0_0t7
private theorem n3660_0_0j8 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3660_0_0v (by simp) n3660_0_0t8
private theorem n3660_0_0j9 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3660_0_0v (by simp) n3660_0_0t9
private theorem n3660_0_0j4 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3660_valid endpointValue3661_valid endpointPass3660_4
private theorem n3660_0_0j10 : SpanFeatureComponent (atomOwner ⟨3660,by decide⟩) 126 (⟨132209977,209715200,by decide,by decide⟩ : ℚ) (⟨446216869,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3660_valid endpointValue3661_valid endpointPass3660_10
theorem atomReplay3660 : Numerics.SpanFeatureBounds (atomOwner ⟨3660,by decide⟩) (atomSpan ⟨3660,by decide⟩) (atomLeft ⟨3660,by decide⟩) (atomRight ⟨3660,by decide⟩) := by
  have hs : atomSpan ⟨3660,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3660,by decide⟩ = (⟨132209977,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3660,by decide⟩ = (⟨446216869,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3660_0_0j0
  · exact n3660_0_0j1
  · exact n3660_0_0j2
  · exact n3660_0_0j3
  · exact n3660_0_0j4
  · exact n3660_0_0j5
  · exact n3660_0_0j6
  · exact n3660_0_0j7
  · exact n3660_0_0j8
  · exact n3660_0_0j9
  · exact n3660_0_0j10
private theorem n3661_0_0j0 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3661_0_0v (by simp) n3661_0_0t0
private theorem n3661_0_0j1 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3661_0_0v (by simp) n3661_0_0t1
private theorem n3661_0_0j2 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3661_0_0v (by simp) n3661_0_0t2
private theorem n3661_0_0j3 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3661_0_0v (by simp) n3661_0_0t3
private theorem n3661_0_0j5 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3661_0_0v (by simp) n3661_0_0t5
private theorem n3661_0_0j6 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3661_0_0v (fun _ => activeSpan126) n3661_0_0t6
private theorem n3661_0_0j7 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3661_0_0v (by simp) n3661_0_0t7
private theorem n3661_0_0j8 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3661_0_0v (by simp) n3661_0_0t8
private theorem n3661_0_0j9 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3661_0_0v (by simp) n3661_0_0t9
private theorem n3661_0_0j4 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3661_valid endpointValue3662_valid endpointPass3661_4
private theorem n3661_0_0j10 : SpanFeatureComponent (atomOwner ⟨3661,by decide⟩) 126 (⟨446216869,707788800,by decide,by decide⟩ : ℚ) (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3661_valid endpointValue3662_valid endpointPass3661_10
theorem atomReplay3661 : Numerics.SpanFeatureBounds (atomOwner ⟨3661,by decide⟩) (atomSpan ⟨3661,by decide⟩) (atomLeft ⟨3661,by decide⟩) (atomRight ⟨3661,by decide⟩) := by
  have hs : atomSpan ⟨3661,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3661,by decide⟩ = (⟨446216869,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3661,by decide⟩ = (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3661_0_0j0
  · exact n3661_0_0j1
  · exact n3661_0_0j2
  · exact n3661_0_0j3
  · exact n3661_0_0j4
  · exact n3661_0_0j5
  · exact n3661_0_0j6
  · exact n3661_0_0j7
  · exact n3661_0_0j8
  · exact n3661_0_0j9
  · exact n3661_0_0j10
private theorem n3662_0_0j0 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3662_0_0v (by simp) n3662_0_0t0
private theorem n3662_0_0j1 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3662_0_0v (by simp) n3662_0_0t1
private theorem n3662_0_0j2 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3662_0_0v (by simp) n3662_0_0t2
private theorem n3662_0_0j3 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3662_0_0v (by simp) n3662_0_0t3
private theorem n3662_0_0j5 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3662_0_0v (by simp) n3662_0_0t5
private theorem n3662_0_0j6 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3662_0_0v (fun _ => activeSpan126) n3662_0_0t6
private theorem n3662_0_0j7 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3662_0_0v (by simp) n3662_0_0t7
private theorem n3662_0_0j8 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3662_0_0v (by simp) n3662_0_0t8
private theorem n3662_0_0j9 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3662_0_0v (by simp) n3662_0_0t9
private theorem n3662_0_0j4 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3662_valid endpointValue3663_valid endpointPass3662_4
private theorem n3662_0_0j10 : SpanFeatureComponent (atomOwner ⟨3662,by decide⟩) 126 (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) (⟨258237,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3662_valid endpointValue3663_valid endpointPass3662_10
theorem atomReplay3662 : Numerics.SpanFeatureBounds (atomOwner ⟨3662,by decide⟩) (atomSpan ⟨3662,by decide⟩) (atomLeft ⟨3662,by decide⟩) (atomRight ⟨3662,by decide⟩) := by
  have hs : atomSpan ⟨3662,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3662,by decide⟩ = (⟨3569801257,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3662,by decide⟩ = (⟨258237,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3662_0_0j0
  · exact n3662_0_0j1
  · exact n3662_0_0j2
  · exact n3662_0_0j3
  · exact n3662_0_0j4
  · exact n3662_0_0j5
  · exact n3662_0_0j6
  · exact n3662_0_0j7
  · exact n3662_0_0j8
  · exact n3662_0_0j9
  · exact n3662_0_0j10
private theorem n3663_0_0j0 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3663_0_0v (by simp) n3663_0_0t0
private theorem n3663_0_0j1 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3663_0_0v (by simp) n3663_0_0t1
private theorem n3663_0_0j2 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3663_0_0v (by simp) n3663_0_0t2
private theorem n3663_0_0j3 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3663_0_0v (by simp) n3663_0_0t3
private theorem n3663_0_0j5 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3663_0_0v (by simp) n3663_0_0t5
private theorem n3663_0_0j6 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3663_0_0v (fun _ => activeSpan126) n3663_0_0t6
private theorem n3663_0_0j7 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3663_0_0v (by simp) n3663_0_0t7
private theorem n3663_0_0j8 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3663_0_0v (by simp) n3663_0_0t8
private theorem n3663_0_0j9 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3663_0_0v (by simp) n3663_0_0t9
private theorem n3663_0_0j4 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3663_valid endpointValue3664_valid endpointPass3663_4
private theorem n3663_0_0j10 : SpanFeatureComponent (atomOwner ⟨3663,by decide⟩) 126 (⟨258237,409600,by decide,by decide⟩ : ℚ) (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3663_valid endpointValue3664_valid endpointPass3663_10
theorem atomReplay3663 : Numerics.SpanFeatureBounds (atomOwner ⟨3663,by decide⟩) (atomSpan ⟨3663,by decide⟩) (atomLeft ⟨3663,by decide⟩) (atomRight ⟨3663,by decide⟩) := by
  have hs : atomSpan ⟨3663,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3663,by decide⟩ = (⟨258237,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3663,by decide⟩ = (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3663_0_0j0
  · exact n3663_0_0j1
  · exact n3663_0_0j2
  · exact n3663_0_0j3
  · exact n3663_0_0j4
  · exact n3663_0_0j5
  · exact n3663_0_0j6
  · exact n3663_0_0j7
  · exact n3663_0_0j8
  · exact n3663_0_0j9
  · exact n3663_0_0j10
private theorem n3664_0_0j0 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3664_0_0v (by simp) n3664_0_0t0
private theorem n3664_0_0j1 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3664_0_0v (by simp) n3664_0_0t1
private theorem n3664_0_0j2 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3664_0_0v (by simp) n3664_0_0t2
private theorem n3664_0_0j3 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3664_0_0v (by simp) n3664_0_0t3
private theorem n3664_0_0j5 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3664_0_0v (by simp) n3664_0_0t5
private theorem n3664_0_0j6 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3664_0_0v (fun _ => activeSpan126) n3664_0_0t6
private theorem n3664_0_0j7 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3664_0_0v (by simp) n3664_0_0t7
private theorem n3664_0_0j8 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3664_0_0v (by simp) n3664_0_0t8
private theorem n3664_0_0j9 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3664_0_0v (by simp) n3664_0_0t9
private theorem n3664_0_0j4 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3664_valid endpointValue3665_valid endpointPass3664_4
private theorem n3664_0_0j10 : SpanFeatureComponent (atomOwner ⟨3664,by decide⟩) 126 (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) (⟨446250563,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3664_valid endpointValue3665_valid endpointPass3664_10
theorem atomReplay3664 : Numerics.SpanFeatureBounds (atomOwner ⟨3664,by decide⟩) (atomSpan ⟨3664,by decide⟩) (atomLeft ⟨3664,by decide⟩) (atomRight ⟨3664,by decide⟩) := by
  have hs : atomSpan ⟨3664,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3664,by decide⟩ = (⟨3569936039,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3664,by decide⟩ = (⟨446250563,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3664_0_0j0
  · exact n3664_0_0j1
  · exact n3664_0_0j2
  · exact n3664_0_0j3
  · exact n3664_0_0j4
  · exact n3664_0_0j5
  · exact n3664_0_0j6
  · exact n3664_0_0j7
  · exact n3664_0_0j8
  · exact n3664_0_0j9
  · exact n3664_0_0j10
private theorem n3665_0_0j0 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3665_0_0v (by simp) n3665_0_0t0
private theorem n3665_0_0j1 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3665_0_0v (by simp) n3665_0_0t1
private theorem n3665_0_0j2 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3665_0_0v (by simp) n3665_0_0t2
private theorem n3665_0_0j3 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3665_0_0v (by simp) n3665_0_0t3
private theorem n3665_0_0j5 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3665_0_0v (by simp) n3665_0_0t5
private theorem n3665_0_0j6 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3665_0_0v (fun _ => activeSpan126) n3665_0_0t6
private theorem n3665_0_0j7 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3665_0_0v (by simp) n3665_0_0t7
private theorem n3665_0_0j8 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3665_0_0v (by simp) n3665_0_0t8
private theorem n3665_0_0j9 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3665_0_0v (by simp) n3665_0_0t9
private theorem n3665_0_0j4 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3665_valid endpointValue3666_valid endpointPass3665_4
private theorem n3665_0_0j10 : SpanFeatureComponent (atomOwner ⟨3665,by decide⟩) 126 (⟨446250563,707788800,by decide,by decide⟩ : ℚ) (⟨132224951,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3665_valid endpointValue3666_valid endpointPass3665_10
theorem atomReplay3665 : Numerics.SpanFeatureBounds (atomOwner ⟨3665,by decide⟩) (atomSpan ⟨3665,by decide⟩) (atomLeft ⟨3665,by decide⟩) (atomRight ⟨3665,by decide⟩) := by
  have hs : atomSpan ⟨3665,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3665,by decide⟩ = (⟨446250563,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3665,by decide⟩ = (⟨132224951,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3665_0_0j0
  · exact n3665_0_0j1
  · exact n3665_0_0j2
  · exact n3665_0_0j3
  · exact n3665_0_0j4
  · exact n3665_0_0j5
  · exact n3665_0_0j6
  · exact n3665_0_0j7
  · exact n3665_0_0j8
  · exact n3665_0_0j9
  · exact n3665_0_0j10
private theorem n3666_0_0j0 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3666_0_0v (by simp) n3666_0_0t0
private theorem n3666_0_0j1 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3666_0_0v (by simp) n3666_0_0t1
private theorem n3666_0_0j2 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3666_0_0v (by simp) n3666_0_0t2
private theorem n3666_0_0j3 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3666_0_0v (by simp) n3666_0_0t3
private theorem n3666_0_0j5 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3666_0_0v (by simp) n3666_0_0t5
private theorem n3666_0_0j6 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3666_0_0v (fun _ => activeSpan126) n3666_0_0t6
private theorem n3666_0_0j7 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3666_0_0v (by simp) n3666_0_0t7
private theorem n3666_0_0j8 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3666_0_0v (by simp) n3666_0_0t8
private theorem n3666_0_0j9 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3666_0_0v (by simp) n3666_0_0t9
private theorem n3666_0_0j4 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3666_valid endpointValue3667_valid endpointPass3666_4
private theorem n3666_0_0j10 : SpanFeatureComponent (atomOwner ⟨3666,by decide⟩) 126 (⟨132224951,209715200,by decide,by decide⟩ : ℚ) (⟨55783493,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3666_valid endpointValue3667_valid endpointPass3666_10
theorem atomReplay3666 : Numerics.SpanFeatureBounds (atomOwner ⟨3666,by decide⟩) (atomSpan ⟨3666,by decide⟩) (atomLeft ⟨3666,by decide⟩) (atomRight ⟨3666,by decide⟩) := by
  have hs : atomSpan ⟨3666,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3666,by decide⟩ = (⟨132224951,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3666,by decide⟩ = (⟨55783493,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3666_0_0j0
  · exact n3666_0_0j1
  · exact n3666_0_0j2
  · exact n3666_0_0j3
  · exact n3666_0_0j4
  · exact n3666_0_0j5
  · exact n3666_0_0j6
  · exact n3666_0_0j7
  · exact n3666_0_0j8
  · exact n3666_0_0j9
  · exact n3666_0_0j10
private theorem n3667_0_0j0 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3667_0_0v (by simp) n3667_0_0t0
private theorem n3667_0_0j1 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3667_0_0v (by simp) n3667_0_0t1
private theorem n3667_0_0j2 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3667_0_0v (by simp) n3667_0_0t2
private theorem n3667_0_0j3 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3667_0_0v (by simp) n3667_0_0t3
private theorem n3667_0_0j5 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3667_0_0v (by simp) n3667_0_0t5
private theorem n3667_0_0j6 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3667_0_0v (fun _ => activeSpan126) n3667_0_0t6
private theorem n3667_0_0j7 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3667_0_0v (by simp) n3667_0_0t7
private theorem n3667_0_0j8 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3667_0_0v (by simp) n3667_0_0t8
private theorem n3667_0_0j9 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3667_0_0v (by simp) n3667_0_0t9
private theorem n3667_0_0j4 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3667_valid endpointValue3668_valid endpointPass3667_4
private theorem n3667_0_0j10 : SpanFeatureComponent (atomOwner ⟨3667,by decide⟩) 126 (⟨55783493,88473600,by decide,by decide⟩ : ℚ) (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3667_valid endpointValue3668_valid endpointPass3667_10
theorem atomReplay3667 : Numerics.SpanFeatureBounds (atomOwner ⟨3667,by decide⟩) (atomSpan ⟨3667,by decide⟩) (atomLeft ⟨3667,by decide⟩) (atomRight ⟨3667,by decide⟩) := by
  have hs : atomSpan ⟨3667,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3667,by decide⟩ = (⟨55783493,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3667,by decide⟩ = (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3667_0_0j0
  · exact n3667_0_0j1
  · exact n3667_0_0j2
  · exact n3667_0_0j3
  · exact n3667_0_0j4
  · exact n3667_0_0j5
  · exact n3667_0_0j6
  · exact n3667_0_0j7
  · exact n3667_0_0j8
  · exact n3667_0_0j9
  · exact n3667_0_0j10
private theorem n3668_0_0j0 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3668_0_0v (by simp) n3668_0_0t0
private theorem n3668_0_0j1 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3668_0_0v (by simp) n3668_0_0t1
private theorem n3668_0_0j2 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3668_0_0v (by simp) n3668_0_0t2
private theorem n3668_0_0j3 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3668_0_0v (by simp) n3668_0_0t3
private theorem n3668_0_0j5 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3668_0_0v (by simp) n3668_0_0t5
private theorem n3668_0_0j6 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3668_0_0v (fun _ => activeSpan126) n3668_0_0t6
private theorem n3668_0_0j7 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3668_0_0v (by simp) n3668_0_0t7
private theorem n3668_0_0j8 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3668_0_0v (by simp) n3668_0_0t8
private theorem n3668_0_0j9 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3668_0_0v (by simp) n3668_0_0t9
private theorem n3668_0_0j4 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3668_valid endpointValue3669_valid endpointPass3668_4
private theorem n3668_0_0j10 : SpanFeatureComponent (atomOwner ⟨3668,by decide⟩) 126 (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) (⟨16529099,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3668_valid endpointValue3669_valid endpointPass3668_10
theorem atomReplay3668 : Numerics.SpanFeatureBounds (atomOwner ⟨3668,by decide⟩) (atomSpan ⟨3668,by decide⟩) (atomLeft ⟨3668,by decide⟩) (atomRight ⟨3668,by decide⟩) := by
  have hs : atomSpan ⟨3668,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3668,by decide⟩ = (⟨3570214123,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3668,by decide⟩ = (⟨16529099,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3668_0_0j0
  · exact n3668_0_0j1
  · exact n3668_0_0j2
  · exact n3668_0_0j3
  · exact n3668_0_0j4
  · exact n3668_0_0j5
  · exact n3668_0_0j6
  · exact n3668_0_0j7
  · exact n3668_0_0j8
  · exact n3668_0_0j9
  · exact n3668_0_0j10
private theorem n3669_0_0j0 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3669_0_0v (by simp) n3669_0_0t0
private theorem n3669_0_0j1 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3669_0_0v (by simp) n3669_0_0t1
private theorem n3669_0_0j2 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3669_0_0v (by simp) n3669_0_0t2
private theorem n3669_0_0j3 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3669_0_0v (by simp) n3669_0_0t3
private theorem n3669_0_0j5 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3669_0_0v (by simp) n3669_0_0t5
private theorem n3669_0_0j6 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3669_0_0v (fun _ => activeSpan126) n3669_0_0t6
private theorem n3669_0_0j7 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3669_0_0v (by simp) n3669_0_0t7
private theorem n3669_0_0j8 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3669_0_0v (by simp) n3669_0_0t8
private theorem n3669_0_0j9 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3669_0_0v (by simp) n3669_0_0t9
private theorem n3669_0_0j4 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3669_valid endpointValue3670_valid endpointPass3669_4
private theorem n3669_0_0j10 : SpanFeatureComponent (atomOwner ⟨3669,by decide⟩) 126 (⟨16529099,26214400,by decide,by decide⟩ : ℚ) (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3669_valid endpointValue3670_valid endpointPass3669_10
theorem atomReplay3669 : Numerics.SpanFeatureBounds (atomOwner ⟨3669,by decide⟩) (atomSpan ⟨3669,by decide⟩) (atomLeft ⟨3669,by decide⟩) (atomRight ⟨3669,by decide⟩) := by
  have hs : atomSpan ⟨3669,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3669,by decide⟩ = (⟨16529099,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3669,by decide⟩ = (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3669_0_0j0
  · exact n3669_0_0j1
  · exact n3669_0_0j2
  · exact n3669_0_0j3
  · exact n3669_0_0j4
  · exact n3669_0_0j5
  · exact n3669_0_0j6
  · exact n3669_0_0j7
  · exact n3669_0_0j8
  · exact n3669_0_0j9
  · exact n3669_0_0j10
private theorem n3670_0_0j0 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3670_0_0v (by simp) n3670_0_0t0
private theorem n3670_0_0j1 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3670_0_0v (by simp) n3670_0_0t1
private theorem n3670_0_0j2 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3670_0_0v (by simp) n3670_0_0t2
private theorem n3670_0_0j3 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3670_0_0v (by simp) n3670_0_0t3
private theorem n3670_0_0j5 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3670_0_0v (by simp) n3670_0_0t5
private theorem n3670_0_0j6 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3670_0_0v (fun _ => activeSpan126) n3670_0_0t6
private theorem n3670_0_0j7 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3670_0_0v (by simp) n3670_0_0t7
private theorem n3670_0_0j8 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3670_0_0v (by simp) n3670_0_0t8
private theorem n3670_0_0j9 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3670_0_0v (by simp) n3670_0_0t9
private theorem n3670_0_0j4 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3670_valid endpointValue3671_valid endpointPass3670_4
private theorem n3670_0_0j10 : SpanFeatureComponent (atomOwner ⟨3670,by decide⟩) 126 (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3670_valid endpointValue3671_valid endpointPass3670_10
theorem atomReplay3670 : Numerics.SpanFeatureBounds (atomOwner ⟨3670,by decide⟩) (atomSpan ⟨3670,by decide⟩) (atomLeft ⟨3670,by decide⟩) (atomRight ⟨3670,by decide⟩) := by
  have hs : atomSpan ⟨3670,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3670,by decide⟩ = (⟨28562570171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3670,by decide⟩ = (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3670_0_0j0
  · exact n3670_0_0j1
  · exact n3670_0_0j2
  · exact n3670_0_0j3
  · exact n3670_0_0j4
  · exact n3670_0_0j5
  · exact n3670_0_0j6
  · exact n3670_0_0j7
  · exact n3670_0_0j8
  · exact n3670_0_0j9
  · exact n3670_0_0j10
private theorem n3671_0_0j0 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3671_0_0v (by simp) n3671_0_0t0
private theorem n3671_0_0j1 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3671_0_0v (by simp) n3671_0_0t1
private theorem n3671_0_0j2 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3671_0_0v (by simp) n3671_0_0t2
private theorem n3671_0_0j3 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3671_0_0v (by simp) n3671_0_0t3
private theorem n3671_0_0j5 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3671_0_0v (by simp) n3671_0_0t5
private theorem n3671_0_0j6 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3671_0_0v (fun _ => activeSpan126) n3671_0_0t6
private theorem n3671_0_0j7 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3671_0_0v (by simp) n3671_0_0t7
private theorem n3671_0_0j8 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3671_0_0v (by simp) n3671_0_0t8
private theorem n3671_0_0j9 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3671_0_0v (by simp) n3671_0_0t9
private theorem n3671_0_0j4 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3671_valid endpointValue3672_valid endpointPass3671_4
private theorem n3671_0_0j10 : SpanFeatureComponent (atomOwner ⟨3671,by decide⟩) 126 (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3671_valid endpointValue3672_valid endpointPass3671_10
theorem atomReplay3671 : Numerics.SpanFeatureBounds (atomOwner ⟨3671,by decide⟩) (atomSpan ⟨3671,by decide⟩) (atomLeft ⟨3671,by decide⟩) (atomRight ⟨3671,by decide⟩) := by
  have hs : atomSpan ⟨3671,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3671,by decide⟩ = (⟨3570357329,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3671,by decide⟩ = (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3671_0_0j0
  · exact n3671_0_0j1
  · exact n3671_0_0j2
  · exact n3671_0_0j3
  · exact n3671_0_0j4
  · exact n3671_0_0j5
  · exact n3671_0_0j6
  · exact n3671_0_0j7
  · exact n3671_0_0j8
  · exact n3671_0_0j9
  · exact n3671_0_0j10
private theorem n3672_0_0j0 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3672_0_0v (by simp) n3672_0_0t0
private theorem n3672_0_0j1 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3672_0_0v (by simp) n3672_0_0t1
private theorem n3672_0_0j2 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3672_0_0v (by simp) n3672_0_0t2
private theorem n3672_0_0j3 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3672_0_0v (by simp) n3672_0_0t3
private theorem n3672_0_0j5 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3672_0_0v (by simp) n3672_0_0t5
private theorem n3672_0_0j6 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3672_0_0v (fun _ => activeSpan126) n3672_0_0t6
private theorem n3672_0_0j7 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3672_0_0v (by simp) n3672_0_0t7
private theorem n3672_0_0j8 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3672_0_0v (by simp) n3672_0_0t8
private theorem n3672_0_0j9 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3672_0_0v (by simp) n3672_0_0t9
private theorem n3672_0_0j4 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3672_valid endpointValue3673_valid endpointPass3672_4
private theorem n3672_0_0j10 : SpanFeatureComponent (atomOwner ⟨3672,by decide⟩) 126 (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) (⟨871687,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3672_valid endpointValue3673_valid endpointPass3672_10
theorem atomReplay3672 : Numerics.SpanFeatureBounds (atomOwner ⟨3672,by decide⟩) (atomSpan ⟨3672,by decide⟩) (atomLeft ⟨3672,by decide⟩) (atomRight ⟨3672,by decide⟩) := by
  have hs : atomSpan ⟨3672,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3672,by decide⟩ = (⟨1057894387,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3672,by decide⟩ = (⟨871687,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3672_0_0j0
  · exact n3672_0_0j1
  · exact n3672_0_0j2
  · exact n3672_0_0j3
  · exact n3672_0_0j4
  · exact n3672_0_0j5
  · exact n3672_0_0j6
  · exact n3672_0_0j7
  · exact n3672_0_0j8
  · exact n3672_0_0j9
  · exact n3672_0_0j10
private theorem n3673_0_0j0 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3673_0_0v (by simp) n3673_0_0t0
private theorem n3673_0_0j1 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3673_0_0v (by simp) n3673_0_0t1
private theorem n3673_0_0j2 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3673_0_0v (by simp) n3673_0_0t2
private theorem n3673_0_0j3 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3673_0_0v (by simp) n3673_0_0t3
private theorem n3673_0_0j5 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3673_0_0v (by simp) n3673_0_0t5
private theorem n3673_0_0j6 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3673_0_0v (fun _ => activeSpan126) n3673_0_0t6
private theorem n3673_0_0j7 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3673_0_0v (by simp) n3673_0_0t7
private theorem n3673_0_0j8 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3673_0_0v (by simp) n3673_0_0t8
private theorem n3673_0_0j9 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3673_0_0v (by simp) n3673_0_0t9
private theorem n3673_0_0j4 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3673_valid endpointValue3674_valid endpointPass3673_4
private theorem n3673_0_0j10 : SpanFeatureComponent (atomOwner ⟨3673,by decide⟩) 126 (⟨871687,1382400,by decide,by decide⟩ : ℚ) (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3673_valid endpointValue3674_valid endpointPass3673_10
theorem atomReplay3673 : Numerics.SpanFeatureBounds (atomOwner ⟨3673,by decide⟩) (atomSpan ⟨3673,by decide⟩) (atomLeft ⟨3673,by decide⟩) (atomRight ⟨3673,by decide⟩) := by
  have hs : atomSpan ⟨3673,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3673,by decide⟩ = (⟨871687,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3673,by decide⟩ = (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3673_0_0j0
  · exact n3673_0_0j1
  · exact n3673_0_0j2
  · exact n3673_0_0j3
  · exact n3673_0_0j4
  · exact n3673_0_0j5
  · exact n3673_0_0j6
  · exact n3673_0_0j7
  · exact n3673_0_0j8
  · exact n3673_0_0j9
  · exact n3673_0_0j10
private theorem n3674_0_0j0 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3674_0_0v (by simp) n3674_0_0t0
private theorem n3674_0_0j1 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3674_0_0v (by simp) n3674_0_0t1
private theorem n3674_0_0j2 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3674_0_0v (by simp) n3674_0_0t2
private theorem n3674_0_0j3 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3674_0_0v (by simp) n3674_0_0t3
private theorem n3674_0_0j5 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3674_0_0v (by simp) n3674_0_0t5
private theorem n3674_0_0j6 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3674_0_0v (fun _ => activeSpan126) n3674_0_0t6
private theorem n3674_0_0j7 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3674_0_0v (by simp) n3674_0_0t7
private theorem n3674_0_0j8 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3674_0_0v (by simp) n3674_0_0t8
private theorem n3674_0_0j9 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3674_0_0v (by simp) n3674_0_0t9
private theorem n3674_0_0j4 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3674_valid endpointValue3675_valid endpointPass3674_4
private theorem n3674_0_0j10 : SpanFeatureComponent (atomOwner ⟨3674,by decide⟩) 126 (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) (⟨132240861,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3674_valid endpointValue3675_valid endpointPass3674_10
theorem atomReplay3674 : Numerics.SpanFeatureBounds (atomOwner ⟨3674,by decide⟩) (atomSpan ⟨3674,by decide⟩) (atomLeft ⟨3674,by decide⟩) (atomRight ⟨3674,by decide⟩) := by
  have hs : atomSpan ⟨3674,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3674,by decide⟩ = (⟨28563732127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3674,by decide⟩ = (⟨132240861,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3674_0_0j0
  · exact n3674_0_0j1
  · exact n3674_0_0j2
  · exact n3674_0_0j3
  · exact n3674_0_0j4
  · exact n3674_0_0j5
  · exact n3674_0_0j6
  · exact n3674_0_0j7
  · exact n3674_0_0j8
  · exact n3674_0_0j9
  · exact n3674_0_0j10
private theorem n3675_0_0j0 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3675_0_0v (by simp) n3675_0_0t0
private theorem n3675_0_0j1 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3675_0_0v (by simp) n3675_0_0t1
private theorem n3675_0_0j2 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3675_0_0v (by simp) n3675_0_0t2
private theorem n3675_0_0j3 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3675_0_0v (by simp) n3675_0_0t3
private theorem n3675_0_0j5 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3675_0_0v (by simp) n3675_0_0t5
private theorem n3675_0_0j6 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3675_0_0v (fun _ => activeSpan126) n3675_0_0t6
private theorem n3675_0_0j7 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3675_0_0v (by simp) n3675_0_0t7
private theorem n3675_0_0j8 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3675_0_0v (by simp) n3675_0_0t8
private theorem n3675_0_0j9 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3675_0_0v (by simp) n3675_0_0t9
private theorem n3675_0_0j4 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3675_valid endpointValue3676_valid endpointPass3675_4
private theorem n3675_0_0j10 : SpanFeatureComponent (atomOwner ⟨3675,by decide⟩) 126 (⟨132240861,209715200,by decide,by decide⟩ : ℚ) (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3675_valid endpointValue3676_valid endpointPass3675_10
theorem atomReplay3675 : Numerics.SpanFeatureBounds (atomOwner ⟨3675,by decide⟩) (atomSpan ⟨3675,by decide⟩) (atomLeft ⟨3675,by decide⟩) (atomRight ⟨3675,by decide⟩) := by
  have hs : atomSpan ⟨3675,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3675,by decide⟩ = (⟨132240861,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3675,by decide⟩ = (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3675_0_0j0
  · exact n3675_0_0j1
  · exact n3675_0_0j2
  · exact n3675_0_0j3
  · exact n3675_0_0j4
  · exact n3675_0_0j5
  · exact n3675_0_0j6
  · exact n3675_0_0j7
  · exact n3675_0_0j8
  · exact n3675_0_0j9
  · exact n3675_0_0j10
private theorem n3676_0_0j0 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3676_0_0v (by simp) n3676_0_0t0
private theorem n3676_0_0j1 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3676_0_0v (by simp) n3676_0_0t1
private theorem n3676_0_0j2 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3676_0_0v (by simp) n3676_0_0t2
private theorem n3676_0_0j3 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3676_0_0v (by simp) n3676_0_0t3
private theorem n3676_0_0j5 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3676_0_0v (by simp) n3676_0_0t5
private theorem n3676_0_0j6 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3676_0_0v (fun _ => activeSpan126) n3676_0_0t6
private theorem n3676_0_0j7 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3676_0_0v (by simp) n3676_0_0t7
private theorem n3676_0_0j8 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3676_0_0v (by simp) n3676_0_0t8
private theorem n3676_0_0j9 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3676_0_0v (by simp) n3676_0_0t9
private theorem n3676_0_0j4 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3676_valid endpointValue3677_valid endpointPass3676_4
private theorem n3676_0_0j10 : SpanFeatureComponent (atomOwner ⟨3676,by decide⟩) 126 (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) (⟨446322151,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3676_valid endpointValue3677_valid endpointPass3676_10
theorem atomReplay3676 : Numerics.SpanFeatureBounds (atomOwner ⟨3676,by decide⟩) (atomSpan ⟨3676,by decide⟩) (atomLeft ⟨3676,by decide⟩) (atomRight ⟨3676,by decide⟩) := by
  have hs : atomSpan ⟨3676,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3676,by decide⟩ = (⟨28564321157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3676,by decide⟩ = (⟨446322151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3676_0_0j0
  · exact n3676_0_0j1
  · exact n3676_0_0j2
  · exact n3676_0_0j3
  · exact n3676_0_0j4
  · exact n3676_0_0j5
  · exact n3676_0_0j6
  · exact n3676_0_0j7
  · exact n3676_0_0j8
  · exact n3676_0_0j9
  · exact n3676_0_0j10
private theorem n3677_0_0j0 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3677_0_0v (by simp) n3677_0_0t0
private theorem n3677_0_0j1 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3677_0_0v (by simp) n3677_0_0t1
private theorem n3677_0_0j2 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3677_0_0v (by simp) n3677_0_0t2
private theorem n3677_0_0j3 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3677_0_0v (by simp) n3677_0_0t3
private theorem n3677_0_0j5 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3677_0_0v (by simp) n3677_0_0t5
private theorem n3677_0_0j6 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3677_0_0v (fun _ => activeSpan126) n3677_0_0t6
private theorem n3677_0_0j7 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3677_0_0v (by simp) n3677_0_0t7
private theorem n3677_0_0j8 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3677_0_0v (by simp) n3677_0_0t8
private theorem n3677_0_0j9 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3677_0_0v (by simp) n3677_0_0t9
private theorem n3677_0_0j4 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3677_valid endpointValue3678_valid endpointPass3677_4
private theorem n3677_0_0j10 : SpanFeatureComponent (atomOwner ⟨3677,by decide⟩) 126 (⟨446322151,707788800,by decide,by decide⟩ : ℚ) (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3677_valid endpointValue3678_valid endpointPass3677_10
theorem atomReplay3677 : Numerics.SpanFeatureBounds (atomOwner ⟨3677,by decide⟩) (atomSpan ⟨3677,by decide⟩) (atomLeft ⟨3677,by decide⟩) (atomRight ⟨3677,by decide⟩) := by
  have hs : atomSpan ⟨3677,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3677,by decide⟩ = (⟨446322151,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3677,by decide⟩ = (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3677_0_0j0
  · exact n3677_0_0j1
  · exact n3677_0_0j2
  · exact n3677_0_0j3
  · exact n3677_0_0j4
  · exact n3677_0_0j5
  · exact n3677_0_0j6
  · exact n3677_0_0j7
  · exact n3677_0_0j8
  · exact n3677_0_0j9
  · exact n3677_0_0j10
private theorem n3678_0_0j0 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3678_0_0v (by simp) n3678_0_0t0
private theorem n3678_0_0j1 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3678_0_0v (by simp) n3678_0_0t1
private theorem n3678_0_0j2 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3678_0_0v (by simp) n3678_0_0t2
private theorem n3678_0_0j3 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3678_0_0v (by simp) n3678_0_0t3
private theorem n3678_0_0j5 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3678_0_0v (by simp) n3678_0_0t5
private theorem n3678_0_0j6 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3678_0_0v (fun _ => activeSpan126) n3678_0_0t6
private theorem n3678_0_0j7 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3678_0_0v (by simp) n3678_0_0t7
private theorem n3678_0_0j8 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3678_0_0v (by simp) n3678_0_0t8
private theorem n3678_0_0j9 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3678_0_0v (by simp) n3678_0_0t9
private theorem n3678_0_0j4 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3678_valid endpointValue3679_valid endpointPass3678_4
private theorem n3678_0_0j10 : SpanFeatureComponent (atomOwner ⟨3678,by decide⟩) 126 (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3678_valid endpointValue3679_valid endpointPass3678_10
theorem atomReplay3678 : Numerics.SpanFeatureBounds (atomOwner ⟨3678,by decide⟩) (atomSpan ⟨3678,by decide⟩) (atomLeft ⟨3678,by decide⟩) (atomRight ⟨3678,by decide⟩) := by
  have hs : atomSpan ⟨3678,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3678,by decide⟩ = (⟨1057959833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3678,by decide⟩ = (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3678_0_0j0
  · exact n3678_0_0j1
  · exact n3678_0_0j2
  · exact n3678_0_0j3
  · exact n3678_0_0j4
  · exact n3678_0_0j5
  · exact n3678_0_0j6
  · exact n3678_0_0j7
  · exact n3678_0_0j8
  · exact n3678_0_0j9
  · exact n3678_0_0j10
private theorem n3679_0_0j0 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3679_0_0v (by simp) n3679_0_0t0
private theorem n3679_0_0j1 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3679_0_0v (by simp) n3679_0_0t1
private theorem n3679_0_0j2 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3679_0_0v (by simp) n3679_0_0t2
private theorem n3679_0_0j3 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3679_0_0v (by simp) n3679_0_0t3
private theorem n3679_0_0j5 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3679_0_0v (by simp) n3679_0_0t5
private theorem n3679_0_0j6 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3679_0_0v (fun _ => activeSpan126) n3679_0_0t6
private theorem n3679_0_0j7 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3679_0_0v (by simp) n3679_0_0t7
private theorem n3679_0_0j8 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3679_0_0v (by simp) n3679_0_0t8
private theorem n3679_0_0j9 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3679_0_0v (by simp) n3679_0_0t9
private theorem n3679_0_0j4 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3679_valid endpointValue3680_valid endpointPass3679_4
private theorem n3679_0_0j10 : SpanFeatureComponent (atomOwner ⟨3679,by decide⟩) 126 (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3679_valid endpointValue3680_valid endpointPass3679_10
theorem atomReplay3679 : Numerics.SpanFeatureBounds (atomOwner ⟨3679,by decide⟩) (atomSpan ⟨3679,by decide⟩) (atomLeft ⟨3679,by decide⟩) (atomRight ⟨3679,by decide⟩) := by
  have hs : atomSpan ⟨3679,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3679,by decide⟩ = (⟨3570651829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3679,by decide⟩ = (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3679_0_0j0
  · exact n3679_0_0j1
  · exact n3679_0_0j2
  · exact n3679_0_0j3
  · exact n3679_0_0j4
  · exact n3679_0_0j5
  · exact n3679_0_0j6
  · exact n3679_0_0j7
  · exact n3679_0_0j8
  · exact n3679_0_0j9
  · exact n3679_0_0j10

theorem replayPart114 : CoversIndices AtomReplayed 3648 3680 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3648 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3648
  · intro h
    exact atomReplay3649
  · intro h
    exact atomReplay3650
  · intro h
    exact atomReplay3651
  · intro h
    exact atomReplay3652
  · intro h
    exact atomReplay3653
  · intro h
    exact atomReplay3654
  · intro h
    exact atomReplay3655
  · intro h
    exact atomReplay3656
  · intro h
    exact atomReplay3657
  · intro h
    exact atomReplay3658
  · intro h
    exact atomReplay3659
  · intro h
    exact atomReplay3660
  · intro h
    exact atomReplay3661
  · intro h
    exact atomReplay3662
  · intro h
    exact atomReplay3663
  · intro h
    exact atomReplay3664
  · intro h
    exact atomReplay3665
  · intro h
    exact atomReplay3666
  · intro h
    exact atomReplay3667
  · intro h
    exact atomReplay3668
  · intro h
    exact atomReplay3669
  · intro h
    exact atomReplay3670
  · intro h
    exact atomReplay3671
  · intro h
    exact atomReplay3672
  · intro h
    exact atomReplay3673
  · intro h
    exact atomReplay3674
  · intro h
    exact atomReplay3675
  · intro h
    exact atomReplay3676
  · intro h
    exact atomReplay3677
  · intro h
    exact atomReplay3678
  · intro h
    exact atomReplay3679
end Frankl.CertificateFeature
