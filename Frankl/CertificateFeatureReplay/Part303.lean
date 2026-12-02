import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part303
import Frankl.CertificateFeatureReplay.Part301
import Frankl.CertificateActiveSets.Part033
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9696_0_0j0 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9696_0_0v (by simp) n9696_0_0t0
private theorem n9696_0_0j1 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9696_0_0v (by simp) n9696_0_0t1
private theorem n9696_0_0j2 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9696_0_0v (by simp) n9696_0_0t2
private theorem n9696_0_0j3 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9696_0_0v (by simp) n9696_0_0t3
private theorem n9696_0_0j5 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9696_0_0v (by simp) n9696_0_0t5
private theorem n9696_0_0j6 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9696_0_0v (fun _ => activeSpan135) n9696_0_0t6
private theorem n9696_0_0j7 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9696_0_0v (by simp) n9696_0_0t7
private theorem n9696_0_0j8 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9696_0_0v (by simp) n9696_0_0t8
private theorem n9696_0_0j9 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9696_0_0v (by simp) n9696_0_0t9
private theorem n9696_0_0j4 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9696_valid endpointValue9697_valid endpointPass9696_4
private theorem n9696_0_0j10 : SpanFeatureComponent (atomOwner ⟨9696,by decide⟩) 135 (⟨481262867,707788800,by decide,by decide⟩ : ℚ) (⟨60158573,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9696_valid endpointValue9697_valid endpointPass9696_10
theorem atomReplay9696 : Numerics.SpanFeatureBounds (atomOwner ⟨9696,by decide⟩) (atomSpan ⟨9696,by decide⟩) (atomLeft ⟨9696,by decide⟩) (atomRight ⟨9696,by decide⟩) := by
  have hs : atomSpan ⟨9696,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9696,by decide⟩ = (⟨481262867,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9696,by decide⟩ = (⟨60158573,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9696_0_0j0
  · exact n9696_0_0j1
  · exact n9696_0_0j2
  · exact n9696_0_0j3
  · exact n9696_0_0j4
  · exact n9696_0_0j5
  · exact n9696_0_0j6
  · exact n9696_0_0j7
  · exact n9696_0_0j8
  · exact n9696_0_0j9
  · exact n9696_0_0j10
private theorem n9697_0_0j0 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9697_0_0v (by simp) n9697_0_0t0
private theorem n9697_0_0j1 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9697_0_0v (by simp) n9697_0_0t1
private theorem n9697_0_0j2 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9697_0_0v (by simp) n9697_0_0t2
private theorem n9697_0_0j3 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9697_0_0v (by simp) n9697_0_0t3
private theorem n9697_0_0j5 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9697_0_0v (by simp) n9697_0_0t5
private theorem n9697_0_0j6 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9697_0_0v (fun _ => activeSpan135) n9697_0_0t6
private theorem n9697_0_0j7 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9697_0_0v (by simp) n9697_0_0t7
private theorem n9697_0_0j8 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9697_0_0v (by simp) n9697_0_0t8
private theorem n9697_0_0j9 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9697_0_0v (by simp) n9697_0_0t9
private theorem n9697_0_0j4 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9697_valid endpointValue9698_valid endpointPass9697_4
private theorem n9697_0_0j10 : SpanFeatureComponent (atomOwner ⟨9697,by decide⟩) 135 (⟨60158573,88473600,by decide,by decide⟩ : ℚ) (⟨3564991,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9697_valid endpointValue9698_valid endpointPass9697_10
theorem atomReplay9697 : Numerics.SpanFeatureBounds (atomOwner ⟨9697,by decide⟩) (atomSpan ⟨9697,by decide⟩) (atomLeft ⟨9697,by decide⟩) (atomRight ⟨9697,by decide⟩) := by
  have hs : atomSpan ⟨9697,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9697,by decide⟩ = (⟨60158573,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9697,by decide⟩ = (⟨3564991,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9697_0_0j0
  · exact n9697_0_0j1
  · exact n9697_0_0j2
  · exact n9697_0_0j3
  · exact n9697_0_0j4
  · exact n9697_0_0j5
  · exact n9697_0_0j6
  · exact n9697_0_0j7
  · exact n9697_0_0j8
  · exact n9697_0_0j9
  · exact n9697_0_0j10
private theorem n9698_0_0j0 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9698_0_0v (by simp) n9698_0_0t0
private theorem n9698_0_0j1 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9698_0_0v (by simp) n9698_0_0t1
private theorem n9698_0_0j2 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9698_0_0v (by simp) n9698_0_0t2
private theorem n9698_0_0j3 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9698_0_0v (by simp) n9698_0_0t3
private theorem n9698_0_0j5 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9698_0_0v (by simp) n9698_0_0t5
private theorem n9698_0_0j6 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9698_0_0v (fun _ => activeSpan135) n9698_0_0t6
private theorem n9698_0_0j7 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9698_0_0v (by simp) n9698_0_0t7
private theorem n9698_0_0j8 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9698_0_0v (by simp) n9698_0_0t8
private theorem n9698_0_0j9 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9698_0_0v (by simp) n9698_0_0t9
private theorem n9698_0_0j4 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9698_valid endpointValue9699_valid endpointPass9698_4
private theorem n9698_0_0j10 : SpanFeatureComponent (atomOwner ⟨9698,by decide⟩) 135 (⟨3564991,5242880,by decide,by decide⟩ : ℚ) (⟨939997,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9698_valid endpointValue9699_valid endpointPass9698_10
theorem atomReplay9698 : Numerics.SpanFeatureBounds (atomOwner ⟨9698,by decide⟩) (atomSpan ⟨9698,by decide⟩) (atomLeft ⟨9698,by decide⟩) (atomRight ⟨9698,by decide⟩) := by
  have hs : atomSpan ⟨9698,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9698,by decide⟩ = (⟨3564991,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9698,by decide⟩ = (⟨939997,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9698_0_0j0
  · exact n9698_0_0j1
  · exact n9698_0_0j2
  · exact n9698_0_0j3
  · exact n9698_0_0j4
  · exact n9698_0_0j5
  · exact n9698_0_0j6
  · exact n9698_0_0j7
  · exact n9698_0_0j8
  · exact n9698_0_0j9
  · exact n9698_0_0j10
private theorem n9699_0_0j0 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9699_0_0v (by simp) n9699_0_0t0
private theorem n9699_0_0j1 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9699_0_0v (by simp) n9699_0_0t1
private theorem n9699_0_0j2 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9699_0_0v (by simp) n9699_0_0t2
private theorem n9699_0_0j3 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9699_0_0v (by simp) n9699_0_0t3
private theorem n9699_0_0j5 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9699_0_0v (by simp) n9699_0_0t5
private theorem n9699_0_0j6 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9699_0_0v (fun _ => activeSpan135) n9699_0_0t6
private theorem n9699_0_0j7 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9699_0_0v (by simp) n9699_0_0t7
private theorem n9699_0_0j8 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9699_0_0v (by simp) n9699_0_0t8
private theorem n9699_0_0j9 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9699_0_0v (by simp) n9699_0_0t9
private theorem n9699_0_0j4 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9699_valid endpointValue9700_valid endpointPass9699_4
private theorem n9699_0_0j10 : SpanFeatureComponent (atomOwner ⟨9699,by decide⟩) 135 (⟨939997,1382400,by decide,by decide⟩ : ℚ) (⟨96256523,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9699_valid endpointValue9700_valid endpointPass9699_10
theorem atomReplay9699 : Numerics.SpanFeatureBounds (atomOwner ⟨9699,by decide⟩) (atomSpan ⟨9699,by decide⟩) (atomLeft ⟨9699,by decide⟩) (atomRight ⟨9699,by decide⟩) := by
  have hs : atomSpan ⟨9699,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9699,by decide⟩ = (⟨939997,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9699,by decide⟩ = (⟨96256523,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9699_0_0j0
  · exact n9699_0_0j1
  · exact n9699_0_0j2
  · exact n9699_0_0j3
  · exact n9699_0_0j4
  · exact n9699_0_0j5
  · exact n9699_0_0j6
  · exact n9699_0_0j7
  · exact n9699_0_0j8
  · exact n9699_0_0j9
  · exact n9699_0_0j10
private theorem n9700_0_0j0 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9700_0_0v (by simp) n9700_0_0t0
private theorem n9700_0_0j1 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9700_0_0v (by simp) n9700_0_0t1
private theorem n9700_0_0j2 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9700_0_0v (by simp) n9700_0_0t2
private theorem n9700_0_0j3 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9700_0_0v (by simp) n9700_0_0t3
private theorem n9700_0_0j5 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9700_0_0v (by simp) n9700_0_0t5
private theorem n9700_0_0j6 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9700_0_0v (fun _ => activeSpan135) n9700_0_0t6
private theorem n9700_0_0j7 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9700_0_0v (by simp) n9700_0_0t7
private theorem n9700_0_0j8 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9700_0_0v (by simp) n9700_0_0t8
private theorem n9700_0_0j9 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9700_0_0v (by simp) n9700_0_0t9
private theorem n9700_0_0j4 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9700_valid endpointValue9701_valid endpointPass9700_4
private theorem n9700_0_0j10 : SpanFeatureComponent (atomOwner ⟨9700,by decide⟩) 135 (⟨96256523,141557760,by decide,by decide⟩ : ℚ) (⟨2228177,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9700_valid endpointValue9701_valid endpointPass9700_10
theorem atomReplay9700 : Numerics.SpanFeatureBounds (atomOwner ⟨9700,by decide⟩) (atomSpan ⟨9700,by decide⟩) (atomLeft ⟨9700,by decide⟩) (atomRight ⟨9700,by decide⟩) := by
  have hs : atomSpan ⟨9700,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9700,by decide⟩ = (⟨96256523,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9700,by decide⟩ = (⟨2228177,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9700_0_0j0
  · exact n9700_0_0j1
  · exact n9700_0_0j2
  · exact n9700_0_0j3
  · exact n9700_0_0j4
  · exact n9700_0_0j5
  · exact n9700_0_0j6
  · exact n9700_0_0j7
  · exact n9700_0_0j8
  · exact n9700_0_0j9
  · exact n9700_0_0j10
private theorem n9701_0_0j0 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9701_0_0v (by simp) n9701_0_0t0
private theorem n9701_0_0j1 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9701_0_0v (by simp) n9701_0_0t1
private theorem n9701_0_0j2 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9701_0_0v (by simp) n9701_0_0t2
private theorem n9701_0_0j3 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9701_0_0v (by simp) n9701_0_0t3
private theorem n9701_0_0j5 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9701_0_0v (by simp) n9701_0_0t5
private theorem n9701_0_0j6 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9701_0_0v (fun _ => activeSpan135) n9701_0_0t6
private theorem n9701_0_0j7 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9701_0_0v (by simp) n9701_0_0t7
private theorem n9701_0_0j8 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9701_0_0v (by simp) n9701_0_0t8
private theorem n9701_0_0j9 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9701_0_0v (by simp) n9701_0_0t9
private theorem n9701_0_0j4 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9701_valid endpointValue9702_valid endpointPass9701_4
private theorem n9701_0_0j10 : SpanFeatureComponent (atomOwner ⟨9701,by decide⟩) 135 (⟨2228177,3276800,by decide,by decide⟩ : ℚ) (⟨1504037,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9701_valid endpointValue9702_valid endpointPass9701_10
theorem atomReplay9701 : Numerics.SpanFeatureBounds (atomOwner ⟨9701,by decide⟩) (atomSpan ⟨9701,by decide⟩) (atomLeft ⟨9701,by decide⟩) (atomRight ⟨9701,by decide⟩) := by
  have hs : atomSpan ⟨9701,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9701,by decide⟩ = (⟨2228177,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9701,by decide⟩ = (⟨1504037,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9701_0_0j0
  · exact n9701_0_0j1
  · exact n9701_0_0j2
  · exact n9701_0_0j3
  · exact n9701_0_0j4
  · exact n9701_0_0j5
  · exact n9701_0_0j6
  · exact n9701_0_0j7
  · exact n9701_0_0j8
  · exact n9701_0_0j9
  · exact n9701_0_0j10
private theorem n9702_0_0j0 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9702_0_0v (by simp) n9702_0_0t0
private theorem n9702_0_0j1 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9702_0_0v (by simp) n9702_0_0t1
private theorem n9702_0_0j2 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9702_0_0v (by simp) n9702_0_0t2
private theorem n9702_0_0j3 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9702_0_0v (by simp) n9702_0_0t3
private theorem n9702_0_0j5 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9702_0_0v (by simp) n9702_0_0t5
private theorem n9702_0_0j6 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9702_0_0v (fun _ => activeSpan135) n9702_0_0t6
private theorem n9702_0_0j7 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9702_0_0v (by simp) n9702_0_0t7
private theorem n9702_0_0j8 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9702_0_0v (by simp) n9702_0_0t8
private theorem n9702_0_0j9 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9702_0_0v (by simp) n9702_0_0t9
private theorem n9702_0_0j4 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9702_valid endpointValue9703_valid endpointPass9702_4
private theorem n9702_0_0j10 : SpanFeatureComponent (atomOwner ⟨9702,by decide⟩) 135 (⟨1504037,2211840,by decide,by decide⟩ : ℚ) (⟨17,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9702_valid endpointValue9703_valid endpointPass9702_10
theorem atomReplay9702 : Numerics.SpanFeatureBounds (atomOwner ⟨9702,by decide⟩) (atomSpan ⟨9702,by decide⟩) (atomLeft ⟨9702,by decide⟩) (atomRight ⟨9702,by decide⟩) := by
  have hs : atomSpan ⟨9702,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9702,by decide⟩ = (⟨1504037,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9702,by decide⟩ = (⟨17,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9702_0_0j0
  · exact n9702_0_0j1
  · exact n9702_0_0j2
  · exact n9702_0_0j3
  · exact n9702_0_0j4
  · exact n9702_0_0j5
  · exact n9702_0_0j6
  · exact n9702_0_0j7
  · exact n9702_0_0j8
  · exact n9702_0_0j9
  · exact n9702_0_0j10
private theorem n9703_0_0j0 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9703_0_0v (by simp) n9703_0_0t0
private theorem n9703_0_0j1 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9703_0_0v (by simp) n9703_0_0t1
private theorem n9703_0_0j2 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9703_0_0v (by simp) n9703_0_0t2
private theorem n9703_0_0j3 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9703_0_0v (by simp) n9703_0_0t3
private theorem n9703_0_0j5 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9703_0_0v (by simp) n9703_0_0t5
private theorem n9703_0_0j6 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9703_0_0v (fun _ => activeSpan136) n9703_0_0t6
private theorem n9703_0_0j7 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9703_0_0v (by simp) n9703_0_0t7
private theorem n9703_0_0j8 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9703_0_0v (by simp) n9703_0_0t8
private theorem n9703_0_0j9 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9703_0_0v (by simp) n9703_0_0t9
private theorem n9703_0_0j4 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9703_valid endpointValue9704_valid endpointPass9703_4
private theorem n9703_0_0j10 : SpanFeatureComponent (atomOwner ⟨9703,by decide⟩) 136 (⟨17,25,by decide,by decide⟩ : ℚ) (⟨7520327,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9703_valid endpointValue9704_valid endpointPass9703_10
theorem atomReplay9703 : Numerics.SpanFeatureBounds (atomOwner ⟨9703,by decide⟩) (atomSpan ⟨9703,by decide⟩) (atomLeft ⟨9703,by decide⟩) (atomRight ⟨9703,by decide⟩) := by
  have hs : atomSpan ⟨9703,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9703,by decide⟩ = (⟨17,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9703,by decide⟩ = (⟨7520327,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9703_0_0j0
  · exact n9703_0_0j1
  · exact n9703_0_0j2
  · exact n9703_0_0j3
  · exact n9703_0_0j4
  · exact n9703_0_0j5
  · exact n9703_0_0j6
  · exact n9703_0_0j7
  · exact n9703_0_0j8
  · exact n9703_0_0j9
  · exact n9703_0_0j10
private theorem n9704_0_0j0 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9704_0_0v (by simp) n9704_0_0t0
private theorem n9704_0_0j1 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9704_0_0v (by simp) n9704_0_0t1
private theorem n9704_0_0j2 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9704_0_0v (by simp) n9704_0_0t2
private theorem n9704_0_0j3 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9704_0_0v (by simp) n9704_0_0t3
private theorem n9704_0_0j5 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9704_0_0v (by simp) n9704_0_0t5
private theorem n9704_0_0j6 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9704_0_0v (fun _ => activeSpan136) n9704_0_0t6
private theorem n9704_0_0j7 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9704_0_0v (by simp) n9704_0_0t7
private theorem n9704_0_0j8 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9704_0_0v (by simp) n9704_0_0t8
private theorem n9704_0_0j9 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9704_0_0v (by simp) n9704_0_0t9
private theorem n9704_0_0j4 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9704_valid endpointValue9705_valid endpointPass9704_4
private theorem n9704_0_0j10 : SpanFeatureComponent (atomOwner ⟨9704,by decide⟩) 136 (⟨7520327,11059200,by decide,by decide⟩ : ℚ) (⟨2228271,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9704_valid endpointValue9705_valid endpointPass9704_10
theorem atomReplay9704 : Numerics.SpanFeatureBounds (atomOwner ⟨9704,by decide⟩) (atomSpan ⟨9704,by decide⟩) (atomLeft ⟨9704,by decide⟩) (atomRight ⟨9704,by decide⟩) := by
  have hs : atomSpan ⟨9704,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9704,by decide⟩ = (⟨7520327,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9704,by decide⟩ = (⟨2228271,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9704_0_0j0
  · exact n9704_0_0j1
  · exact n9704_0_0j2
  · exact n9704_0_0j3
  · exact n9704_0_0j4
  · exact n9704_0_0j5
  · exact n9704_0_0j6
  · exact n9704_0_0j7
  · exact n9704_0_0j8
  · exact n9704_0_0j9
  · exact n9704_0_0j10
private theorem n9705_0_0j0 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9705_0_0v (by simp) n9705_0_0t0
private theorem n9705_0_0j1 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9705_0_0v (by simp) n9705_0_0t1
private theorem n9705_0_0j2 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9705_0_0v (by simp) n9705_0_0t2
private theorem n9705_0_0j3 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9705_0_0v (by simp) n9705_0_0t3
private theorem n9705_0_0j5 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9705_0_0v (by simp) n9705_0_0t5
private theorem n9705_0_0j6 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9705_0_0v (fun _ => activeSpan136) n9705_0_0t6
private theorem n9705_0_0j7 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9705_0_0v (by simp) n9705_0_0t7
private theorem n9705_0_0j8 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9705_0_0v (by simp) n9705_0_0t8
private theorem n9705_0_0j9 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9705_0_0v (by simp) n9705_0_0t9
private theorem n9705_0_0j4 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9705_valid endpointValue9706_valid endpointPass9705_4
private theorem n9705_0_0j10 : SpanFeatureComponent (atomOwner ⟨9705,by decide⟩) 136 (⟨2228271,3276800,by decide,by decide⟩ : ℚ) (⟨481310153,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9705_valid endpointValue9706_valid endpointPass9705_10
theorem atomReplay9705 : Numerics.SpanFeatureBounds (atomOwner ⟨9705,by decide⟩) (atomSpan ⟨9705,by decide⟩) (atomLeft ⟨9705,by decide⟩) (atomRight ⟨9705,by decide⟩) := by
  have hs : atomSpan ⟨9705,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9705,by decide⟩ = (⟨2228271,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9705,by decide⟩ = (⟨481310153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9705_0_0j0
  · exact n9705_0_0j1
  · exact n9705_0_0j2
  · exact n9705_0_0j3
  · exact n9705_0_0j4
  · exact n9705_0_0j5
  · exact n9705_0_0j6
  · exact n9705_0_0j7
  · exact n9705_0_0j8
  · exact n9705_0_0j9
  · exact n9705_0_0j10
private theorem n9706_0_0j0 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9706_0_0v (by simp) n9706_0_0t0
private theorem n9706_0_0j1 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9706_0_0v (by simp) n9706_0_0t1
private theorem n9706_0_0j2 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9706_0_0v (by simp) n9706_0_0t2
private theorem n9706_0_0j3 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9706_0_0v (by simp) n9706_0_0t3
private theorem n9706_0_0j5 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9706_0_0v (by simp) n9706_0_0t5
private theorem n9706_0_0j6 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9706_0_0v (fun _ => activeSpan136) n9706_0_0t6
private theorem n9706_0_0j7 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9706_0_0v (by simp) n9706_0_0t7
private theorem n9706_0_0j8 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9706_0_0v (by simp) n9706_0_0t8
private theorem n9706_0_0j9 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9706_0_0v (by simp) n9706_0_0t9
private theorem n9706_0_0j4 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9706_valid endpointValue9707_valid endpointPass9706_4
private theorem n9706_0_0j10 : SpanFeatureComponent (atomOwner ⟨9706,by decide⟩) 136 (⟨481310153,707788800,by decide,by decide⟩ : ℚ) (⟨940067,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9706_valid endpointValue9707_valid endpointPass9706_10
theorem atomReplay9706 : Numerics.SpanFeatureBounds (atomOwner ⟨9706,by decide⟩) (atomSpan ⟨9706,by decide⟩) (atomLeft ⟨9706,by decide⟩) (atomRight ⟨9706,by decide⟩) := by
  have hs : atomSpan ⟨9706,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9706,by decide⟩ = (⟨481310153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9706,by decide⟩ = (⟨940067,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9706_0_0j0
  · exact n9706_0_0j1
  · exact n9706_0_0j2
  · exact n9706_0_0j3
  · exact n9706_0_0j4
  · exact n9706_0_0j5
  · exact n9706_0_0j6
  · exact n9706_0_0j7
  · exact n9706_0_0j8
  · exact n9706_0_0j9
  · exact n9706_0_0j10
private theorem n9707_0_0j0 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9707_0_0v (by simp) n9707_0_0t0
private theorem n9707_0_0j1 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9707_0_0v (by simp) n9707_0_0t1
private theorem n9707_0_0j2 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9707_0_0v (by simp) n9707_0_0t2
private theorem n9707_0_0j3 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9707_0_0v (by simp) n9707_0_0t3
private theorem n9707_0_0j5 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9707_0_0v (by simp) n9707_0_0t5
private theorem n9707_0_0j6 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9707_0_0v (fun _ => activeSpan136) n9707_0_0t6
private theorem n9707_0_0j7 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9707_0_0v (by simp) n9707_0_0t7
private theorem n9707_0_0j8 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9707_0_0v (by simp) n9707_0_0t8
private theorem n9707_0_0j9 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9707_0_0v (by simp) n9707_0_0t9
private theorem n9707_0_0j4 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9707_valid endpointValue9708_valid endpointPass9707_4
private theorem n9707_0_0j10 : SpanFeatureComponent (atomOwner ⟨9707,by decide⟩) 136 (⟨940067,1382400,by decide,by decide⟩ : ℚ) (⟨17826629,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9707_valid endpointValue9708_valid endpointPass9707_10
theorem atomReplay9707 : Numerics.SpanFeatureBounds (atomOwner ⟨9707,by decide⟩) (atomSpan ⟨9707,by decide⟩) (atomLeft ⟨9707,by decide⟩) (atomRight ⟨9707,by decide⟩) := by
  have hs : atomSpan ⟨9707,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9707,by decide⟩ = (⟨940067,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9707,by decide⟩ = (⟨17826629,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9707_0_0j0
  · exact n9707_0_0j1
  · exact n9707_0_0j2
  · exact n9707_0_0j3
  · exact n9707_0_0j4
  · exact n9707_0_0j5
  · exact n9707_0_0j6
  · exact n9707_0_0j7
  · exact n9707_0_0j8
  · exact n9707_0_0j9
  · exact n9707_0_0j10
private theorem n9708_0_0j0 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9708_0_0v (by simp) n9708_0_0t0
private theorem n9708_0_0j1 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9708_0_0v (by simp) n9708_0_0t1
private theorem n9708_0_0j2 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9708_0_0v (by simp) n9708_0_0t2
private theorem n9708_0_0j3 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9708_0_0v (by simp) n9708_0_0t3
private theorem n9708_0_0j5 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9708_0_0v (by simp) n9708_0_0t5
private theorem n9708_0_0j6 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9708_0_0v (fun _ => activeSpan136) n9708_0_0t6
private theorem n9708_0_0j7 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9708_0_0v (by simp) n9708_0_0t7
private theorem n9708_0_0j8 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9708_0_0v (by simp) n9708_0_0t8
private theorem n9708_0_0j9 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9708_0_0v (by simp) n9708_0_0t9
private theorem n9708_0_0j4 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9708_valid endpointValue9709_valid endpointPass9708_4
private theorem n9708_0_0j10 : SpanFeatureComponent (atomOwner ⟨9708,by decide⟩) 136 (⟨17826629,26214400,by decide,by decide⟩ : ℚ) (⟨60165523,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9708_valid endpointValue9709_valid endpointPass9708_10
theorem atomReplay9708 : Numerics.SpanFeatureBounds (atomOwner ⟨9708,by decide⟩) (atomSpan ⟨9708,by decide⟩) (atomLeft ⟨9708,by decide⟩) (atomRight ⟨9708,by decide⟩) := by
  have hs : atomSpan ⟨9708,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9708,by decide⟩ = (⟨17826629,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9708,by decide⟩ = (⟨60165523,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9708_0_0j0
  · exact n9708_0_0j1
  · exact n9708_0_0j2
  · exact n9708_0_0j3
  · exact n9708_0_0j4
  · exact n9708_0_0j5
  · exact n9708_0_0j6
  · exact n9708_0_0j7
  · exact n9708_0_0j8
  · exact n9708_0_0j9
  · exact n9708_0_0j10
private theorem n9709_0_0j0 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9709_0_0v (by simp) n9709_0_0t0
private theorem n9709_0_0j1 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9709_0_0v (by simp) n9709_0_0t1
private theorem n9709_0_0j2 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9709_0_0v (by simp) n9709_0_0t2
private theorem n9709_0_0j3 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9709_0_0v (by simp) n9709_0_0t3
private theorem n9709_0_0j5 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9709_0_0v (by simp) n9709_0_0t5
private theorem n9709_0_0j6 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9709_0_0v (fun _ => activeSpan136) n9709_0_0t6
private theorem n9709_0_0j7 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9709_0_0v (by simp) n9709_0_0t7
private theorem n9709_0_0j8 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9709_0_0v (by simp) n9709_0_0t8
private theorem n9709_0_0j9 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9709_0_0v (by simp) n9709_0_0t9
private theorem n9709_0_0j4 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9709_valid endpointValue9710_valid endpointPass9709_4
private theorem n9709_0_0j10 : SpanFeatureComponent (atomOwner ⟨9709,by decide⟩) 136 (⟨60165523,88473600,by decide,by decide⟩ : ℚ) (⟨481329901,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9709_valid endpointValue9710_valid endpointPass9709_10
theorem atomReplay9709 : Numerics.SpanFeatureBounds (atomOwner ⟨9709,by decide⟩) (atomSpan ⟨9709,by decide⟩) (atomLeft ⟨9709,by decide⟩) (atomRight ⟨9709,by decide⟩) := by
  have hs : atomSpan ⟨9709,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9709,by decide⟩ = (⟨60165523,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9709,by decide⟩ = (⟨481329901,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9709_0_0j0
  · exact n9709_0_0j1
  · exact n9709_0_0j2
  · exact n9709_0_0j3
  · exact n9709_0_0j4
  · exact n9709_0_0j5
  · exact n9709_0_0j6
  · exact n9709_0_0j7
  · exact n9709_0_0j8
  · exact n9709_0_0j9
  · exact n9709_0_0j10
private theorem n9710_0_0j0 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9710_0_0v (by simp) n9710_0_0t0
private theorem n9710_0_0j1 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9710_0_0v (by simp) n9710_0_0t1
private theorem n9710_0_0j2 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9710_0_0v (by simp) n9710_0_0t2
private theorem n9710_0_0j3 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9710_0_0v (by simp) n9710_0_0t3
private theorem n9710_0_0j5 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9710_0_0v (by simp) n9710_0_0t5
private theorem n9710_0_0j6 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9710_0_0v (fun _ => activeSpan136) n9710_0_0t6
private theorem n9710_0_0j7 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9710_0_0v (by simp) n9710_0_0t7
private theorem n9710_0_0j8 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9710_0_0v (by simp) n9710_0_0t8
private theorem n9710_0_0j9 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9710_0_0v (by simp) n9710_0_0t9
private theorem n9710_0_0j4 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9710_valid endpointValue9711_valid endpointPass9710_4
private theorem n9710_0_0j10 : SpanFeatureComponent (atomOwner ⟨9710,by decide⟩) 136 (⟨481329901,707788800,by decide,by decide⟩ : ℚ) (⟨278551,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9710_valid endpointValue9711_valid endpointPass9710_10
theorem atomReplay9710 : Numerics.SpanFeatureBounds (atomOwner ⟨9710,by decide⟩) (atomSpan ⟨9710,by decide⟩) (atomLeft ⟨9710,by decide⟩) (atomRight ⟨9710,by decide⟩) := by
  have hs : atomSpan ⟨9710,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9710,by decide⟩ = (⟨481329901,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9710,by decide⟩ = (⟨278551,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9710_0_0j0
  · exact n9710_0_0j1
  · exact n9710_0_0j2
  · exact n9710_0_0j3
  · exact n9710_0_0j4
  · exact n9710_0_0j5
  · exact n9710_0_0j6
  · exact n9710_0_0j7
  · exact n9710_0_0j8
  · exact n9710_0_0j9
  · exact n9710_0_0j10
private theorem n9711_0_0j0 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9711_0_0v (by simp) n9711_0_0t0
private theorem n9711_0_0j1 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9711_0_0v (by simp) n9711_0_0t1
private theorem n9711_0_0j2 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9711_0_0v (by simp) n9711_0_0t2
private theorem n9711_0_0j3 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9711_0_0v (by simp) n9711_0_0t3
private theorem n9711_0_0j5 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9711_0_0v (by simp) n9711_0_0t5
private theorem n9711_0_0j6 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9711_0_0v (fun _ => activeSpan136) n9711_0_0t6
private theorem n9711_0_0j7 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9711_0_0v (by simp) n9711_0_0t7
private theorem n9711_0_0j8 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9711_0_0v (by simp) n9711_0_0t8
private theorem n9711_0_0j9 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9711_0_0v (by simp) n9711_0_0t9
private theorem n9711_0_0j4 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9711_valid endpointValue9712_valid endpointPass9711_4
private theorem n9711_0_0j10 : SpanFeatureComponent (atomOwner ⟨9711,by decide⟩) 136 (⟨278551,409600,by decide,by decide⟩ : ℚ) (⟨481342859,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9711_valid endpointValue9712_valid endpointPass9711_10
theorem atomReplay9711 : Numerics.SpanFeatureBounds (atomOwner ⟨9711,by decide⟩) (atomSpan ⟨9711,by decide⟩) (atomLeft ⟨9711,by decide⟩) (atomRight ⟨9711,by decide⟩) := by
  have hs : atomSpan ⟨9711,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9711,by decide⟩ = (⟨278551,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9711,by decide⟩ = (⟨481342859,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9711_0_0j0
  · exact n9711_0_0j1
  · exact n9711_0_0j2
  · exact n9711_0_0j3
  · exact n9711_0_0j4
  · exact n9711_0_0j5
  · exact n9711_0_0j6
  · exact n9711_0_0j7
  · exact n9711_0_0j8
  · exact n9711_0_0j9
  · exact n9711_0_0j10
private theorem n9712_0_0j0 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9712_0_0v (by simp) n9712_0_0t0
private theorem n9712_0_0j1 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9712_0_0v (by simp) n9712_0_0t1
private theorem n9712_0_0j2 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9712_0_0v (by simp) n9712_0_0t2
private theorem n9712_0_0j3 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9712_0_0v (by simp) n9712_0_0t3
private theorem n9712_0_0j5 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9712_0_0v (by simp) n9712_0_0t5
private theorem n9712_0_0j6 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9712_0_0v (fun _ => activeSpan136) n9712_0_0t6
private theorem n9712_0_0j7 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9712_0_0v (by simp) n9712_0_0t7
private theorem n9712_0_0j8 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9712_0_0v (by simp) n9712_0_0t8
private theorem n9712_0_0j9 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9712_0_0v (by simp) n9712_0_0t9
private theorem n9712_0_0j4 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9712_valid endpointValue9713_valid endpointPass9712_4
private theorem n9712_0_0j10 : SpanFeatureComponent (atomOwner ⟨9712,by decide⟩) 136 (⟨481342859,707788800,by decide,by decide⟩ : ℚ) (⟨142621159,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9712_valid endpointValue9713_valid endpointPass9712_10
theorem atomReplay9712 : Numerics.SpanFeatureBounds (atomOwner ⟨9712,by decide⟩) (atomSpan ⟨9712,by decide⟩) (atomLeft ⟨9712,by decide⟩) (atomRight ⟨9712,by decide⟩) := by
  have hs : atomSpan ⟨9712,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9712,by decide⟩ = (⟨481342859,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9712,by decide⟩ = (⟨142621159,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9712_0_0j0
  · exact n9712_0_0j1
  · exact n9712_0_0j2
  · exact n9712_0_0j3
  · exact n9712_0_0j4
  · exact n9712_0_0j5
  · exact n9712_0_0j6
  · exact n9712_0_0j7
  · exact n9712_0_0j8
  · exact n9712_0_0j9
  · exact n9712_0_0j10
private theorem n9713_0_0j0 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9713_0_0v (by simp) n9713_0_0t0
private theorem n9713_0_0j1 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9713_0_0v (by simp) n9713_0_0t1
private theorem n9713_0_0j2 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9713_0_0v (by simp) n9713_0_0t2
private theorem n9713_0_0j3 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9713_0_0v (by simp) n9713_0_0t3
private theorem n9713_0_0j5 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9713_0_0v (by simp) n9713_0_0t5
private theorem n9713_0_0j6 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9713_0_0v (fun _ => activeSpan136) n9713_0_0t6
private theorem n9713_0_0j7 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9713_0_0v (by simp) n9713_0_0t7
private theorem n9713_0_0j8 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9713_0_0v (by simp) n9713_0_0t8
private theorem n9713_0_0j9 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9713_0_0v (by simp) n9713_0_0t9
private theorem n9713_0_0j4 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9713_valid endpointValue9714_valid endpointPass9713_4
private theorem n9713_0_0j10 : SpanFeatureComponent (atomOwner ⟨9713,by decide⟩) 136 (⟨142621159,209715200,by decide,by decide⟩ : ℚ) (⟨60168761,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9713_valid endpointValue9714_valid endpointPass9713_10
theorem atomReplay9713 : Numerics.SpanFeatureBounds (atomOwner ⟨9713,by decide⟩) (atomSpan ⟨9713,by decide⟩) (atomLeft ⟨9713,by decide⟩) (atomRight ⟨9713,by decide⟩) := by
  have hs : atomSpan ⟨9713,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9713,by decide⟩ = (⟨142621159,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9713,by decide⟩ = (⟨60168761,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9713_0_0j0
  · exact n9713_0_0j1
  · exact n9713_0_0j2
  · exact n9713_0_0j3
  · exact n9713_0_0j4
  · exact n9713_0_0j5
  · exact n9713_0_0j6
  · exact n9713_0_0j7
  · exact n9713_0_0j8
  · exact n9713_0_0j9
  · exact n9713_0_0j10
private theorem n9714_0_0j0 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9714_0_0v (by simp) n9714_0_0t0
private theorem n9714_0_0j1 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9714_0_0v (by simp) n9714_0_0t1
private theorem n9714_0_0j2 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9714_0_0v (by simp) n9714_0_0t2
private theorem n9714_0_0j3 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9714_0_0v (by simp) n9714_0_0t3
private theorem n9714_0_0j5 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9714_0_0v (by simp) n9714_0_0t5
private theorem n9714_0_0j6 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9714_0_0v (fun _ => activeSpan136) n9714_0_0t6
private theorem n9714_0_0j7 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9714_0_0v (by simp) n9714_0_0t7
private theorem n9714_0_0j8 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9714_0_0v (by simp) n9714_0_0t8
private theorem n9714_0_0j9 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9714_0_0v (by simp) n9714_0_0t9
private theorem n9714_0_0j4 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9714_valid endpointValue9715_valid endpointPass9714_4
private theorem n9714_0_0j10 : SpanFeatureComponent (atomOwner ⟨9714,by decide⟩) 136 (⟨60168761,88473600,by decide,by decide⟩ : ℚ) (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9714_valid endpointValue9715_valid endpointPass9714_10
theorem atomReplay9714 : Numerics.SpanFeatureBounds (atomOwner ⟨9714,by decide⟩) (atomSpan ⟨9714,by decide⟩) (atomLeft ⟨9714,by decide⟩) (atomRight ⟨9714,by decide⟩) := by
  have hs : atomSpan ⟨9714,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9714,by decide⟩ = (⟨60168761,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9714,by decide⟩ = (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9714_0_0j0
  · exact n9714_0_0j1
  · exact n9714_0_0j2
  · exact n9714_0_0j3
  · exact n9714_0_0j4
  · exact n9714_0_0j5
  · exact n9714_0_0j6
  · exact n9714_0_0j7
  · exact n9714_0_0j8
  · exact n9714_0_0j9
  · exact n9714_0_0j10
private theorem n9715_0_0j0 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9715_0_0v (by simp) n9715_0_0t0
private theorem n9715_0_0j1 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9715_0_0v (by simp) n9715_0_0t1
private theorem n9715_0_0j2 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9715_0_0v (by simp) n9715_0_0t2
private theorem n9715_0_0j3 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9715_0_0v (by simp) n9715_0_0t3
private theorem n9715_0_0j5 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9715_0_0v (by simp) n9715_0_0t5
private theorem n9715_0_0j6 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9715_0_0v (fun _ => activeSpan136) n9715_0_0t6
private theorem n9715_0_0j7 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9715_0_0v (by simp) n9715_0_0t7
private theorem n9715_0_0j8 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9715_0_0v (by simp) n9715_0_0t8
private theorem n9715_0_0j9 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9715_0_0v (by simp) n9715_0_0t9
private theorem n9715_0_0j4 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9715_valid endpointValue9716_valid endpointPass9715_4
private theorem n9715_0_0j10 : SpanFeatureComponent (atomOwner ⟨9715,by decide⟩) 136 (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) (⟨17828067,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9715_valid endpointValue9716_valid endpointPass9715_10
theorem atomReplay9715 : Numerics.SpanFeatureBounds (atomOwner ⟨9715,by decide⟩) (atomSpan ⟨9715,by decide⟩) (atomLeft ⟨9715,by decide⟩) (atomRight ⟨9715,by decide⟩) := by
  have hs : atomSpan ⟨9715,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9715,by decide⟩ = (⟨3850831099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9715,by decide⟩ = (⟨17828067,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9715_0_0j0
  · exact n9715_0_0j1
  · exact n9715_0_0j2
  · exact n9715_0_0j3
  · exact n9715_0_0j4
  · exact n9715_0_0j5
  · exact n9715_0_0j6
  · exact n9715_0_0j7
  · exact n9715_0_0j8
  · exact n9715_0_0j9
  · exact n9715_0_0j10
private theorem n9716_0_0j0 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9716_0_0v (by simp) n9716_0_0t0
private theorem n9716_0_0j1 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9716_0_0v (by simp) n9716_0_0t1
private theorem n9716_0_0j2 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9716_0_0v (by simp) n9716_0_0t2
private theorem n9716_0_0j3 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9716_0_0v (by simp) n9716_0_0t3
private theorem n9716_0_0j5 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9716_0_0v (by simp) n9716_0_0t5
private theorem n9716_0_0j6 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9716_0_0v (fun _ => activeSpan136) n9716_0_0t6
private theorem n9716_0_0j7 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9716_0_0v (by simp) n9716_0_0t7
private theorem n9716_0_0j8 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9716_0_0v (by simp) n9716_0_0t8
private theorem n9716_0_0j9 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9716_0_0v (by simp) n9716_0_0t9
private theorem n9716_0_0j4 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9716_valid endpointValue9717_valid endpointPass9716_4
private theorem n9716_0_0j10 : SpanFeatureComponent (atomOwner ⟨9716,by decide⟩) 136 (⟨17828067,26214400,by decide,by decide⟩ : ℚ) (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9716_valid endpointValue9717_valid endpointPass9716_10
theorem atomReplay9716 : Numerics.SpanFeatureBounds (atomOwner ⟨9716,by decide⟩) (atomSpan ⟨9716,by decide⟩) (atomLeft ⟨9716,by decide⟩) (atomRight ⟨9716,by decide⟩) := by
  have hs : atomSpan ⟨9716,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9716,by decide⟩ = (⟨17828067,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9716,by decide⟩ = (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9716_0_0j0
  · exact n9716_0_0j1
  · exact n9716_0_0j2
  · exact n9716_0_0j3
  · exact n9716_0_0j4
  · exact n9716_0_0j5
  · exact n9716_0_0j6
  · exact n9716_0_0j7
  · exact n9716_0_0j8
  · exact n9716_0_0j9
  · exact n9716_0_0j10
private theorem n9717_0_0j0 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9717_0_0v (by simp) n9717_0_0t0
private theorem n9717_0_0j1 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9717_0_0v (by simp) n9717_0_0t1
private theorem n9717_0_0j2 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9717_0_0v (by simp) n9717_0_0t2
private theorem n9717_0_0j3 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9717_0_0v (by simp) n9717_0_0t3
private theorem n9717_0_0j5 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9717_0_0v (by simp) n9717_0_0t5
private theorem n9717_0_0j6 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9717_0_0v (fun _ => activeSpan136) n9717_0_0t6
private theorem n9717_0_0j7 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9717_0_0v (by simp) n9717_0_0t7
private theorem n9717_0_0j8 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9717_0_0v (by simp) n9717_0_0t8
private theorem n9717_0_0j9 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9717_0_0v (by simp) n9717_0_0t9
private theorem n9717_0_0j4 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9717_valid endpointValue9718_valid endpointPass9717_4
private theorem n9717_0_0j10 : SpanFeatureComponent (atomOwner ⟨9717,by decide⟩) 136 (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) (⟨117521,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9717_valid endpointValue9718_valid endpointPass9717_10
theorem atomReplay9717 : Numerics.SpanFeatureBounds (atomOwner ⟨9717,by decide⟩) (atomSpan ⟨9717,by decide⟩) (atomLeft ⟨9717,by decide⟩) (atomRight ⟨9717,by decide⟩) := by
  have hs : atomSpan ⟨9717,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9717,by decide⟩ = (⟨3850894817,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9717,by decide⟩ = (⟨117521,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9717_0_0j0
  · exact n9717_0_0j1
  · exact n9717_0_0j2
  · exact n9717_0_0j3
  · exact n9717_0_0j4
  · exact n9717_0_0j5
  · exact n9717_0_0j6
  · exact n9717_0_0j7
  · exact n9717_0_0j8
  · exact n9717_0_0j9
  · exact n9717_0_0j10
private theorem n9718_0_0j0 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9718_0_0v (by simp) n9718_0_0t0
private theorem n9718_0_0j1 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9718_0_0v (by simp) n9718_0_0t1
private theorem n9718_0_0j2 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9718_0_0v (by simp) n9718_0_0t2
private theorem n9718_0_0j3 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9718_0_0v (by simp) n9718_0_0t3
private theorem n9718_0_0j5 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9718_0_0v (by simp) n9718_0_0t5
private theorem n9718_0_0j6 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9718_0_0v (fun _ => activeSpan136) n9718_0_0t6
private theorem n9718_0_0j7 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9718_0_0v (by simp) n9718_0_0t7
private theorem n9718_0_0j8 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9718_0_0v (by simp) n9718_0_0t8
private theorem n9718_0_0j9 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9718_0_0v (by simp) n9718_0_0t9
private theorem n9718_0_0j4 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9718_valid endpointValue9719_valid endpointPass9718_4
private theorem n9718_0_0j10 : SpanFeatureComponent (atomOwner ⟨9718,by decide⟩) 136 (⟨117521,172800,by decide,by decide⟩ : ℚ) (⟨142628237,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9718_valid endpointValue9719_valid endpointPass9718_10
theorem atomReplay9718 : Numerics.SpanFeatureBounds (atomOwner ⟨9718,by decide⟩) (atomSpan ⟨9718,by decide⟩) (atomLeft ⟨9718,by decide⟩) (atomRight ⟨9718,by decide⟩) := by
  have hs : atomSpan ⟨9718,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9718,by decide⟩ = (⟨117521,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9718,by decide⟩ = (⟨142628237,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9718_0_0j0
  · exact n9718_0_0j1
  · exact n9718_0_0j2
  · exact n9718_0_0j3
  · exact n9718_0_0j4
  · exact n9718_0_0j5
  · exact n9718_0_0j6
  · exact n9718_0_0j7
  · exact n9718_0_0j8
  · exact n9718_0_0j9
  · exact n9718_0_0j10
private theorem n9719_0_0j0 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9719_0_0v (by simp) n9719_0_0t0
private theorem n9719_0_0j1 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9719_0_0v (by simp) n9719_0_0t1
private theorem n9719_0_0j2 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9719_0_0v (by simp) n9719_0_0t2
private theorem n9719_0_0j3 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9719_0_0v (by simp) n9719_0_0t3
private theorem n9719_0_0j5 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9719_0_0v (by simp) n9719_0_0t5
private theorem n9719_0_0j6 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9719_0_0v (fun _ => activeSpan136) n9719_0_0t6
private theorem n9719_0_0j7 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9719_0_0v (by simp) n9719_0_0t7
private theorem n9719_0_0j8 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9719_0_0v (by simp) n9719_0_0t8
private theorem n9719_0_0j9 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9719_0_0v (by simp) n9719_0_0t9
private theorem n9719_0_0j4 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9719_valid endpointValue9720_valid endpointPass9719_4
private theorem n9719_0_0j10 : SpanFeatureComponent (atomOwner ⟨9719,by decide⟩) 136 (⟨142628237,209715200,by decide,by decide⟩ : ℚ) (⟨481374703,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9719_valid endpointValue9720_valid endpointPass9719_10
theorem atomReplay9719 : Numerics.SpanFeatureBounds (atomOwner ⟨9719,by decide⟩) (atomSpan ⟨9719,by decide⟩) (atomLeft ⟨9719,by decide⟩) (atomRight ⟨9719,by decide⟩) := by
  have hs : atomSpan ⟨9719,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9719,by decide⟩ = (⟨142628237,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9719,by decide⟩ = (⟨481374703,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9719_0_0j0
  · exact n9719_0_0j1
  · exact n9719_0_0j2
  · exact n9719_0_0j3
  · exact n9719_0_0j4
  · exact n9719_0_0j5
  · exact n9719_0_0j6
  · exact n9719_0_0j7
  · exact n9719_0_0j8
  · exact n9719_0_0j9
  · exact n9719_0_0j10
private theorem n9720_0_0j0 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9720_0_0v (by simp) n9720_0_0t0
private theorem n9720_0_0j1 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9720_0_0v (by simp) n9720_0_0t1
private theorem n9720_0_0j2 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9720_0_0v (by simp) n9720_0_0t2
private theorem n9720_0_0j3 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9720_0_0v (by simp) n9720_0_0t3
private theorem n9720_0_0j5 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9720_0_0v (by simp) n9720_0_0t5
private theorem n9720_0_0j6 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9720_0_0v (fun _ => activeSpan136) n9720_0_0t6
private theorem n9720_0_0j7 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9720_0_0v (by simp) n9720_0_0t7
private theorem n9720_0_0j8 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9720_0_0v (by simp) n9720_0_0t8
private theorem n9720_0_0j9 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9720_0_0v (by simp) n9720_0_0t9
private theorem n9720_0_0j4 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9720_valid endpointValue9721_valid endpointPass9720_4
private theorem n9720_0_0j10 : SpanFeatureComponent (atomOwner ⟨9720,by decide⟩) 136 (⟨481374703,707788800,by decide,by decide⟩ : ℚ) (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9720_valid endpointValue9721_valid endpointPass9720_10
theorem atomReplay9720 : Numerics.SpanFeatureBounds (atomOwner ⟨9720,by decide⟩) (atomSpan ⟨9720,by decide⟩) (atomLeft ⟨9720,by decide⟩) (atomRight ⟨9720,by decide⟩) := by
  have hs : atomSpan ⟨9720,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9720,by decide⟩ = (⟨481374703,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9720,by decide⟩ = (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9720_0_0j0
  · exact n9720_0_0j1
  · exact n9720_0_0j2
  · exact n9720_0_0j3
  · exact n9720_0_0j4
  · exact n9720_0_0j5
  · exact n9720_0_0j6
  · exact n9720_0_0j7
  · exact n9720_0_0j8
  · exact n9720_0_0j9
  · exact n9720_0_0j10
private theorem n9721_0_0j0 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9721_0_0v (by simp) n9721_0_0t0
private theorem n9721_0_0j1 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9721_0_0v (by simp) n9721_0_0t1
private theorem n9721_0_0j2 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9721_0_0v (by simp) n9721_0_0t2
private theorem n9721_0_0j3 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9721_0_0v (by simp) n9721_0_0t3
private theorem n9721_0_0j5 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9721_0_0v (by simp) n9721_0_0t5
private theorem n9721_0_0j6 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9721_0_0v (fun _ => activeSpan136) n9721_0_0t6
private theorem n9721_0_0j7 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9721_0_0v (by simp) n9721_0_0t7
private theorem n9721_0_0j8 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9721_0_0v (by simp) n9721_0_0t8
private theorem n9721_0_0j9 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9721_0_0v (by simp) n9721_0_0t9
private theorem n9721_0_0j4 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9721_valid endpointValue9722_valid endpointPass9721_4
private theorem n9721_0_0j10 : SpanFeatureComponent (atomOwner ⟨9721,by decide⟩) 136 (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) (⟨2228629,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9721_valid endpointValue9722_valid endpointPass9721_10
theorem atomReplay9721 : Numerics.SpanFeatureBounds (atomOwner ⟨9721,by decide⟩) (atomSpan ⟨9721,by decide⟩) (atomLeft ⟨9721,by decide⟩) (atomRight ⟨9721,by decide⟩) := by
  have hs : atomSpan ⟨9721,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9721,by decide⟩ = (⟨3851033797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9721,by decide⟩ = (⟨2228629,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9721_0_0j0
  · exact n9721_0_0j1
  · exact n9721_0_0j2
  · exact n9721_0_0j3
  · exact n9721_0_0j4
  · exact n9721_0_0j5
  · exact n9721_0_0j6
  · exact n9721_0_0j7
  · exact n9721_0_0j8
  · exact n9721_0_0j9
  · exact n9721_0_0j10
private theorem n9722_0_0j0 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9722_0_0v (by simp) n9722_0_0t0
private theorem n9722_0_0j1 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9722_0_0v (by simp) n9722_0_0t1
private theorem n9722_0_0j2 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9722_0_0v (by simp) n9722_0_0t2
private theorem n9722_0_0j3 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9722_0_0v (by simp) n9722_0_0t3
private theorem n9722_0_0j5 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9722_0_0v (by simp) n9722_0_0t5
private theorem n9722_0_0j6 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9722_0_0v (fun _ => activeSpan136) n9722_0_0t6
private theorem n9722_0_0j7 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9722_0_0v (by simp) n9722_0_0t7
private theorem n9722_0_0j8 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9722_0_0v (by simp) n9722_0_0t8
private theorem n9722_0_0j9 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9722_0_0v (by simp) n9722_0_0t9
private theorem n9722_0_0j4 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9722_valid endpointValue9723_valid endpointPass9722_4
private theorem n9722_0_0j10 : SpanFeatureComponent (atomOwner ⟨9722,by decide⟩) 136 (⟨2228629,3276800,by decide,by decide⟩ : ℚ) (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9722_valid endpointValue9723_valid endpointPass9722_10
theorem atomReplay9722 : Numerics.SpanFeatureBounds (atomOwner ⟨9722,by decide⟩) (atomSpan ⟨9722,by decide⟩) (atomLeft ⟨9722,by decide⟩) (atomRight ⟨9722,by decide⟩) := by
  have hs : atomSpan ⟨9722,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9722,by decide⟩ = (⟨2228629,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9722,by decide⟩ = (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9722_0_0j0
  · exact n9722_0_0j1
  · exact n9722_0_0j2
  · exact n9722_0_0j3
  · exact n9722_0_0j4
  · exact n9722_0_0j5
  · exact n9722_0_0j6
  · exact n9722_0_0j7
  · exact n9722_0_0j8
  · exact n9722_0_0j9
  · exact n9722_0_0j10
private theorem n9723_0_0j0 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9723_0_0v (by simp) n9723_0_0t0
private theorem n9723_0_0j1 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9723_0_0v (by simp) n9723_0_0t1
private theorem n9723_0_0j2 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9723_0_0v (by simp) n9723_0_0t2
private theorem n9723_0_0j3 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9723_0_0v (by simp) n9723_0_0t3
private theorem n9723_0_0j5 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9723_0_0v (by simp) n9723_0_0t5
private theorem n9723_0_0j6 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9723_0_0v (fun _ => activeSpan136) n9723_0_0t6
private theorem n9723_0_0j7 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9723_0_0v (by simp) n9723_0_0t7
private theorem n9723_0_0j8 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9723_0_0v (by simp) n9723_0_0t8
private theorem n9723_0_0j9 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9723_0_0v (by simp) n9723_0_0t9
private theorem n9723_0_0j4 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9723_valid endpointValue9724_valid endpointPass9723_4
private theorem n9723_0_0j10 : SpanFeatureComponent (atomOwner ⟨9723,by decide⟩) 136 (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) (⟨481393493,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9723_valid endpointValue9724_valid endpointPass9723_10
theorem atomReplay9723 : Numerics.SpanFeatureBounds (atomOwner ⟨9723,by decide⟩) (atomSpan ⟨9723,by decide⟩) (atomLeft ⟨9723,by decide⟩) (atomRight ⟨9723,by decide⟩) := by
  have hs : atomSpan ⟨9723,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9723,by decide⟩ = (⟨3851108963,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9723,by decide⟩ = (⟨481393493,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9723_0_0j0
  · exact n9723_0_0j1
  · exact n9723_0_0j2
  · exact n9723_0_0j3
  · exact n9723_0_0j4
  · exact n9723_0_0j5
  · exact n9723_0_0j6
  · exact n9723_0_0j7
  · exact n9723_0_0j8
  · exact n9723_0_0j9
  · exact n9723_0_0j10
private theorem n9724_0_0j0 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9724_0_0v (by simp) n9724_0_0t0
private theorem n9724_0_0j1 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9724_0_0v (by simp) n9724_0_0t1
private theorem n9724_0_0j2 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9724_0_0v (by simp) n9724_0_0t2
private theorem n9724_0_0j3 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9724_0_0v (by simp) n9724_0_0t3
private theorem n9724_0_0j5 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9724_0_0v (by simp) n9724_0_0t5
private theorem n9724_0_0j6 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9724_0_0v (fun _ => activeSpan136) n9724_0_0t6
private theorem n9724_0_0j7 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9724_0_0v (by simp) n9724_0_0t7
private theorem n9724_0_0j8 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9724_0_0v (by simp) n9724_0_0t8
private theorem n9724_0_0j9 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9724_0_0v (by simp) n9724_0_0t9
private theorem n9724_0_0j4 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9724_valid endpointValue9725_valid endpointPass9724_4
private theorem n9724_0_0j10 : SpanFeatureComponent (atomOwner ⟨9724,by decide⟩) 136 (⟨481393493,707788800,by decide,by decide⟩ : ℚ) (⟨142636587,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9724_valid endpointValue9725_valid endpointPass9724_10
theorem atomReplay9724 : Numerics.SpanFeatureBounds (atomOwner ⟨9724,by decide⟩) (atomSpan ⟨9724,by decide⟩) (atomLeft ⟨9724,by decide⟩) (atomRight ⟨9724,by decide⟩) := by
  have hs : atomSpan ⟨9724,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9724,by decide⟩ = (⟨481393493,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9724,by decide⟩ = (⟨142636587,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9724_0_0j0
  · exact n9724_0_0j1
  · exact n9724_0_0j2
  · exact n9724_0_0j3
  · exact n9724_0_0j4
  · exact n9724_0_0j5
  · exact n9724_0_0j6
  · exact n9724_0_0j7
  · exact n9724_0_0j8
  · exact n9724_0_0j9
  · exact n9724_0_0j10
private theorem n9725_0_0j0 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9725_0_0v (by simp) n9725_0_0t0
private theorem n9725_0_0j1 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9725_0_0v (by simp) n9725_0_0t1
private theorem n9725_0_0j2 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9725_0_0v (by simp) n9725_0_0t2
private theorem n9725_0_0j3 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9725_0_0v (by simp) n9725_0_0t3
private theorem n9725_0_0j5 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9725_0_0v (by simp) n9725_0_0t5
private theorem n9725_0_0j6 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9725_0_0v (fun _ => activeSpan136) n9725_0_0t6
private theorem n9725_0_0j7 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9725_0_0v (by simp) n9725_0_0t7
private theorem n9725_0_0j8 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9725_0_0v (by simp) n9725_0_0t8
private theorem n9725_0_0j9 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9725_0_0v (by simp) n9725_0_0t9
private theorem n9725_0_0j4 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9725_valid endpointValue9726_valid endpointPass9725_4
private theorem n9725_0_0j10 : SpanFeatureComponent (atomOwner ⟨9725,by decide⟩) 136 (⟨142636587,209715200,by decide,by decide⟩ : ℚ) (⟨7521931,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9725_valid endpointValue9726_valid endpointPass9725_10
theorem atomReplay9725 : Numerics.SpanFeatureBounds (atomOwner ⟨9725,by decide⟩) (atomSpan ⟨9725,by decide⟩) (atomLeft ⟨9725,by decide⟩) (atomRight ⟨9725,by decide⟩) := by
  have hs : atomSpan ⟨9725,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9725,by decide⟩ = (⟨142636587,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9725,by decide⟩ = (⟨7521931,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9725_0_0j0
  · exact n9725_0_0j1
  · exact n9725_0_0j2
  · exact n9725_0_0j3
  · exact n9725_0_0j4
  · exact n9725_0_0j5
  · exact n9725_0_0j6
  · exact n9725_0_0j7
  · exact n9725_0_0j8
  · exact n9725_0_0j9
  · exact n9725_0_0j10
private theorem n9726_0_0j0 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9726_0_0v (by simp) n9726_0_0t0
private theorem n9726_0_0j1 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9726_0_0v (by simp) n9726_0_0t1
private theorem n9726_0_0j2 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9726_0_0v (by simp) n9726_0_0t2
private theorem n9726_0_0j3 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9726_0_0v (by simp) n9726_0_0t3
private theorem n9726_0_0j5 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9726_0_0v (by simp) n9726_0_0t5
private theorem n9726_0_0j6 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9726_0_0v (fun _ => activeSpan136) n9726_0_0t6
private theorem n9726_0_0j7 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9726_0_0v (by simp) n9726_0_0t7
private theorem n9726_0_0j8 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9726_0_0v (by simp) n9726_0_0t8
private theorem n9726_0_0j9 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9726_0_0v (by simp) n9726_0_0t9
private theorem n9726_0_0j4 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9726_valid endpointValue9727_valid endpointPass9726_4
private theorem n9726_0_0j10 : SpanFeatureComponent (atomOwner ⟨9726,by decide⟩) 136 (⟨7521931,11059200,by decide,by decide⟩ : ℚ) (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9726_valid endpointValue9727_valid endpointPass9726_10
theorem atomReplay9726 : Numerics.SpanFeatureBounds (atomOwner ⟨9726,by decide⟩) (atomSpan ⟨9726,by decide⟩) (atomLeft ⟨9726,by decide⟩) (atomRight ⟨9726,by decide⟩) := by
  have hs : atomSpan ⟨9726,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9726,by decide⟩ = (⟨7521931,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9726,by decide⟩ = (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9726_0_0j0
  · exact n9726_0_0j1
  · exact n9726_0_0j2
  · exact n9726_0_0j3
  · exact n9726_0_0j4
  · exact n9726_0_0j5
  · exact n9726_0_0j6
  · exact n9726_0_0j7
  · exact n9726_0_0j8
  · exact n9726_0_0j9
  · exact n9726_0_0j10
private theorem n9727_0_0j0 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9727_0_0v (by simp) n9727_0_0t0
private theorem n9727_0_0j1 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9727_0_0v (by simp) n9727_0_0t1
private theorem n9727_0_0j2 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9727_0_0v (by simp) n9727_0_0t2
private theorem n9727_0_0j3 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9727_0_0v (by simp) n9727_0_0t3
private theorem n9727_0_0j5 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9727_0_0v (by simp) n9727_0_0t5
private theorem n9727_0_0j6 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9727_0_0v (fun _ => activeSpan136) n9727_0_0t6
private theorem n9727_0_0j7 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9727_0_0v (by simp) n9727_0_0t7
private theorem n9727_0_0j8 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9727_0_0v (by simp) n9727_0_0t8
private theorem n9727_0_0j9 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9727_0_0v (by simp) n9727_0_0t9
private theorem n9727_0_0j4 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9727_valid endpointValue9728_valid endpointPass9727_4
private theorem n9727_0_0j10 : SpanFeatureComponent (atomOwner ⟨9727,by decide⟩) 136 (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) (⟨17830153,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9727_valid endpointValue9728_valid endpointPass9727_10
theorem atomReplay9727 : Numerics.SpanFeatureBounds (atomOwner ⟨9727,by decide⟩) (atomSpan ⟨9727,by decide⟩) (atomLeft ⟨9727,by decide⟩) (atomRight ⟨9727,by decide⟩) := by
  have hs : atomSpan ⟨9727,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9727,by decide⟩ = (⟨3851270407,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9727,by decide⟩ = (⟨17830153,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9727_0_0j0
  · exact n9727_0_0j1
  · exact n9727_0_0j2
  · exact n9727_0_0j3
  · exact n9727_0_0j4
  · exact n9727_0_0j5
  · exact n9727_0_0j6
  · exact n9727_0_0j7
  · exact n9727_0_0j8
  · exact n9727_0_0j9
  · exact n9727_0_0j10

theorem replayPart303 : CoversIndices AtomReplayed 9696 9728 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9696 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9696
  · intro h
    exact atomReplay9697
  · intro h
    exact atomReplay9698
  · intro h
    exact atomReplay9699
  · intro h
    exact atomReplay9700
  · intro h
    exact atomReplay9701
  · intro h
    exact atomReplay9702
  · intro h
    exact atomReplay9703
  · intro h
    exact atomReplay9704
  · intro h
    exact atomReplay9705
  · intro h
    exact atomReplay9706
  · intro h
    exact atomReplay9707
  · intro h
    exact atomReplay9708
  · intro h
    exact atomReplay9709
  · intro h
    exact atomReplay9710
  · intro h
    exact atomReplay9711
  · intro h
    exact atomReplay9712
  · intro h
    exact atomReplay9713
  · intro h
    exact atomReplay9714
  · intro h
    exact atomReplay9715
  · intro h
    exact atomReplay9716
  · intro h
    exact atomReplay9717
  · intro h
    exact atomReplay9718
  · intro h
    exact atomReplay9719
  · intro h
    exact atomReplay9720
  · intro h
    exact atomReplay9721
  · intro h
    exact atomReplay9722
  · intro h
    exact atomReplay9723
  · intro h
    exact atomReplay9724
  · intro h
    exact atomReplay9725
  · intro h
    exact atomReplay9726
  · intro h
    exact atomReplay9727
end Frankl.CertificateFeature
