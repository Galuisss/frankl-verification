import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part411
import Frankl.CertificateFeatureReplay.Part409
import Frankl.CertificateActiveSets.Part049
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part026
import Frankl.CertificateDerivativeRegions.Part045
import Frankl.CertificateDerivativeRegions.Part046
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n13152_0_0j0 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13152_0_0v (by simp) n13152_0_0t0
private theorem n13152_0_0j1 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13152_0_0v (by simp) n13152_0_0t1
private theorem n13152_0_0j2 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13152_0_0v (by simp) n13152_0_0t2
private theorem n13152_0_0j3 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13152_0_0v (by simp) n13152_0_0t3
private theorem n13152_0_0j5 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13152_0_0v (by simp) n13152_0_0t5
private theorem n13152_0_0j6 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13152_0_0v (fun _ => activeSpan199) n13152_0_0t6
private theorem n13152_0_0j7 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13152_0_0v (by simp) n13152_0_0t7
private theorem n13152_0_0j8 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13152_0_0v (by simp) n13152_0_0t8
private theorem n13152_0_0j9 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13152_0_0v (by simp) n13152_0_0t9
private theorem n13152_0_0j4 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13152_valid endpointValue13153_valid endpointPass13152_4
private theorem n13152_0_0j10 : SpanFeatureComponent (atomOwner ⟨13152,by decide⟩) 199 (⟨215,216,by decide,by decide⟩ : ℚ) (⟨1376263,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13152_valid endpointValue13153_valid endpointPass13152_10
theorem atomReplay13152 : Numerics.SpanFeatureBounds (atomOwner ⟨13152,by decide⟩) (atomSpan ⟨13152,by decide⟩) (atomLeft ⟨13152,by decide⟩) (atomRight ⟨13152,by decide⟩) := by
  have hs : atomSpan ⟨13152,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13152,by decide⟩ = (⟨215,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13152,by decide⟩ = (⟨1376263,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13152_0_0j0
  · exact n13152_0_0j1
  · exact n13152_0_0j2
  · exact n13152_0_0j3
  · exact n13152_0_0j4
  · exact n13152_0_0j5
  · exact n13152_0_0j6
  · exact n13152_0_0j7
  · exact n13152_0_0j8
  · exact n13152_0_0j9
  · exact n13152_0_0j10
private theorem n13153_0_0j0 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13153_0_0v (by simp) n13153_0_0t0
private theorem n13153_0_0j1 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13153_0_0v (by simp) n13153_0_0t1
private theorem n13153_0_0j2 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13153_0_0v (by simp) n13153_0_0t2
private theorem n13153_0_0j3 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13153_0_0v (by simp) n13153_0_0t3
private theorem n13153_0_0j5 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13153_0_0v (by simp) n13153_0_0t5
private theorem n13153_0_0j6 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13153_0_0v (fun _ => activeSpan199) n13153_0_0t6
private theorem n13153_0_0j7 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13153_0_0v (by simp) n13153_0_0t7
private theorem n13153_0_0j8 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13153_0_0v (by simp) n13153_0_0t8
private theorem n13153_0_0j9 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13153_0_0v (by simp) n13153_0_0t9
private theorem n13153_0_0j4 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13153_valid endpointValue13154_valid endpointPass13153_4
private theorem n13153_0_0j10 : SpanFeatureComponent (atomOwner ⟨13153,by decide⟩) 199 (⟨1376263,1382400,by decide,by decide⟩ : ℚ) (⟨6373,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13153_valid endpointValue13154_valid endpointPass13153_10
theorem atomReplay13153 : Numerics.SpanFeatureBounds (atomOwner ⟨13153,by decide⟩) (atomSpan ⟨13153,by decide⟩) (atomLeft ⟨13153,by decide⟩) (atomRight ⟨13153,by decide⟩) := by
  have hs : atomSpan ⟨13153,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13153,by decide⟩ = (⟨1376263,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13153,by decide⟩ = (⟨6373,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13153_0_0j0
  · exact n13153_0_0j1
  · exact n13153_0_0j2
  · exact n13153_0_0j3
  · exact n13153_0_0j4
  · exact n13153_0_0j5
  · exact n13153_0_0j6
  · exact n13153_0_0j7
  · exact n13153_0_0j8
  · exact n13153_0_0j9
  · exact n13153_0_0j10
private theorem n13154_0_0j0 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13154_0_0v (by simp) n13154_0_0t0
private theorem n13154_0_0j1 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13154_0_0v (by simp) n13154_0_0t1
private theorem n13154_0_0j2 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13154_0_0v (by simp) n13154_0_0t2
private theorem n13154_0_0j3 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13154_0_0v (by simp) n13154_0_0t3
private theorem n13154_0_0j5 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13154_0_0v (by simp) n13154_0_0t5
private theorem n13154_0_0j6 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13154_0_0v (fun _ => activeSpan199) n13154_0_0t6
private theorem n13154_0_0j7 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13154_0_0v (by simp) n13154_0_0t7
private theorem n13154_0_0j8 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13154_0_0v (by simp) n13154_0_0t8
private theorem n13154_0_0j9 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13154_0_0v (by simp) n13154_0_0t9
private theorem n13154_0_0j4 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13154_valid endpointValue13155_valid endpointPass13154_4
private theorem n13154_0_0j10 : SpanFeatureComponent (atomOwner ⟨13154,by decide⟩) 199 (⟨6373,6400,by decide,by decide⟩ : ℚ) (⟨1376909,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13154_valid endpointValue13155_valid endpointPass13154_10
theorem atomReplay13154 : Numerics.SpanFeatureBounds (atomOwner ⟨13154,by decide⟩) (atomSpan ⟨13154,by decide⟩) (atomLeft ⟨13154,by decide⟩) (atomRight ⟨13154,by decide⟩) := by
  have hs : atomSpan ⟨13154,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13154,by decide⟩ = (⟨6373,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13154,by decide⟩ = (⟨1376909,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13154_0_0j0
  · exact n13154_0_0j1
  · exact n13154_0_0j2
  · exact n13154_0_0j3
  · exact n13154_0_0j4
  · exact n13154_0_0j5
  · exact n13154_0_0j6
  · exact n13154_0_0j7
  · exact n13154_0_0j8
  · exact n13154_0_0j9
  · exact n13154_0_0j10
private theorem n13155_0_0j0 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13155_0_0v (by simp) n13155_0_0t0
private theorem n13155_0_0j1 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13155_0_0v (by simp) n13155_0_0t1
private theorem n13155_0_0j2 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13155_0_0v (by simp) n13155_0_0t2
private theorem n13155_0_0j3 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13155_0_0v (by simp) n13155_0_0t3
private theorem n13155_0_0j5 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13155_0_0v (by simp) n13155_0_0t5
private theorem n13155_0_0j6 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13155_0_0v (fun _ => activeSpan199) n13155_0_0t6
private theorem n13155_0_0j7 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13155_0_0v (by simp) n13155_0_0t7
private theorem n13155_0_0j8 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13155_0_0v (by simp) n13155_0_0t8
private theorem n13155_0_0j9 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13155_0_0v (by simp) n13155_0_0t9
private theorem n13155_0_0j4 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13155_valid endpointValue13156_valid endpointPass13155_4
private theorem n13155_0_0j10 : SpanFeatureComponent (atomOwner ⟨13155,by decide⟩) 199 (⟨1376909,1382400,by decide,by decide⟩ : ℚ) (⟨269,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13155_valid endpointValue13156_valid endpointPass13155_10
theorem atomReplay13155 : Numerics.SpanFeatureBounds (atomOwner ⟨13155,by decide⟩) (atomSpan ⟨13155,by decide⟩) (atomLeft ⟨13155,by decide⟩) (atomRight ⟨13155,by decide⟩) := by
  have hs : atomSpan ⟨13155,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13155,by decide⟩ = (⟨1376909,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13155,by decide⟩ = (⟨269,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13155_0_0j0
  · exact n13155_0_0j1
  · exact n13155_0_0j2
  · exact n13155_0_0j3
  · exact n13155_0_0j4
  · exact n13155_0_0j5
  · exact n13155_0_0j6
  · exact n13155_0_0j7
  · exact n13155_0_0j8
  · exact n13155_0_0j9
  · exact n13155_0_0j10
private theorem n13156_0_0j0 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13156_0_0v (by simp) n13156_0_0t0
private theorem n13156_0_0j1 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13156_0_0v (by simp) n13156_0_0t1
private theorem n13156_0_0j2 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13156_0_0v (by simp) n13156_0_0t2
private theorem n13156_0_0j3 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13156_0_0v (by simp) n13156_0_0t3
private theorem n13156_0_0j5 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13156_0_0v (by simp) n13156_0_0t5
private theorem n13156_0_0j6 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13156_0_0v (fun _ => activeSpan199) n13156_0_0t6
private theorem n13156_0_0j7 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13156_0_0v (by simp) n13156_0_0t7
private theorem n13156_0_0j8 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13156_0_0v (by simp) n13156_0_0t8
private theorem n13156_0_0j9 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13156_0_0v (by simp) n13156_0_0t9
private theorem n13156_0_0j4 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13156_valid endpointValue13157_valid endpointPass13156_4
private theorem n13156_0_0j10 : SpanFeatureComponent (atomOwner ⟨13156,by decide⟩) 199 (⟨269,270,by decide,by decide⟩ : ℚ) (⟨2041,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13156_valid endpointValue13157_valid endpointPass13156_10
theorem atomReplay13156 : Numerics.SpanFeatureBounds (atomOwner ⟨13156,by decide⟩) (atomSpan ⟨13156,by decide⟩) (atomLeft ⟨13156,by decide⟩) (atomRight ⟨13156,by decide⟩) := by
  have hs : atomSpan ⟨13156,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13156,by decide⟩ = (⟨269,270,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13156,by decide⟩ = (⟨2041,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13156_0_0j0
  · exact n13156_0_0j1
  · exact n13156_0_0j2
  · exact n13156_0_0j3
  · exact n13156_0_0j4
  · exact n13156_0_0j5
  · exact n13156_0_0j6
  · exact n13156_0_0j7
  · exact n13156_0_0j8
  · exact n13156_0_0j9
  · exact n13156_0_0j10
private theorem n13157_0_0j0 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13157_0_0v (by simp) n13157_0_0t0
private theorem n13157_0_0j1 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13157_0_0v (by simp) n13157_0_0t1
private theorem n13157_0_0j2 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13157_0_0v (by simp) n13157_0_0t2
private theorem n13157_0_0j3 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13157_0_0v (by simp) n13157_0_0t3
private theorem n13157_0_0j5 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13157_0_0v (by simp) n13157_0_0t5
private theorem n13157_0_0j6 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13157_0_0v (fun _ => activeSpan199) n13157_0_0t6
private theorem n13157_0_0j7 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13157_0_0v (by simp) n13157_0_0t7
private theorem n13157_0_0j8 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13157_0_0v (by simp) n13157_0_0t8
private theorem n13157_0_0j9 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13157_0_0v (by simp) n13157_0_0t9
private theorem n13157_0_0j4 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13157_valid endpointValue13158_valid endpointPass13157_4
private theorem n13157_0_0j10 : SpanFeatureComponent (atomOwner ⟨13157,by decide⟩) 199 (⟨2041,2048,by decide,by decide⟩ : ℚ) (⟨172261,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13157_valid endpointValue13158_valid endpointPass13157_10
theorem atomReplay13157 : Numerics.SpanFeatureBounds (atomOwner ⟨13157,by decide⟩) (atomSpan ⟨13157,by decide⟩) (atomLeft ⟨13157,by decide⟩) (atomRight ⟨13157,by decide⟩) := by
  have hs : atomSpan ⟨13157,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13157,by decide⟩ = (⟨2041,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13157,by decide⟩ = (⟨172261,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13157_0_0j0
  · exact n13157_0_0j1
  · exact n13157_0_0j2
  · exact n13157_0_0j3
  · exact n13157_0_0j4
  · exact n13157_0_0j5
  · exact n13157_0_0j6
  · exact n13157_0_0j7
  · exact n13157_0_0j8
  · exact n13157_0_0j9
  · exact n13157_0_0j10
private theorem n13158_0_0j0 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13158_0_0v (by simp) n13158_0_0t0
private theorem n13158_0_0j1 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13158_0_0v (by simp) n13158_0_0t1
private theorem n13158_0_0j2 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13158_0_0v (by simp) n13158_0_0t2
private theorem n13158_0_0j3 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13158_0_0v (by simp) n13158_0_0t3
private theorem n13158_0_0j5 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13158_0_0v (by simp) n13158_0_0t5
private theorem n13158_0_0j6 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13158_0_0v (fun _ => activeSpan199) n13158_0_0t6
private theorem n13158_0_0j7 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13158_0_0v (by simp) n13158_0_0t7
private theorem n13158_0_0j8 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13158_0_0v (by simp) n13158_0_0t8
private theorem n13158_0_0j9 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13158_0_0v (by simp) n13158_0_0t9
private theorem n13158_0_0j4 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13158_valid endpointValue13159_valid endpointPass13158_4
private theorem n13158_0_0j10 : SpanFeatureComponent (atomOwner ⟨13158,by decide⟩) 199 (⟨172261,172800,by decide,by decide⟩ : ℚ) (⟨1378513,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13158_valid endpointValue13159_valid endpointPass13158_10
theorem atomReplay13158 : Numerics.SpanFeatureBounds (atomOwner ⟨13158,by decide⟩) (atomSpan ⟨13158,by decide⟩) (atomLeft ⟨13158,by decide⟩) (atomRight ⟨13158,by decide⟩) := by
  have hs : atomSpan ⟨13158,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13158,by decide⟩ = (⟨172261,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13158,by decide⟩ = (⟨1378513,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13158_0_0j0
  · exact n13158_0_0j1
  · exact n13158_0_0j2
  · exact n13158_0_0j3
  · exact n13158_0_0j4
  · exact n13158_0_0j5
  · exact n13158_0_0j6
  · exact n13158_0_0j7
  · exact n13158_0_0j8
  · exact n13158_0_0j9
  · exact n13158_0_0j10
private theorem n13159_0_0j0 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13159_0_0v (by simp) n13159_0_0t0
private theorem n13159_0_0j1 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13159_0_0v (by simp) n13159_0_0t1
private theorem n13159_0_0j2 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13159_0_0v (by simp) n13159_0_0t2
private theorem n13159_0_0j3 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13159_0_0v (by simp) n13159_0_0t3
private theorem n13159_0_0j5 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13159_0_0v (by simp) n13159_0_0t5
private theorem n13159_0_0j6 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13159_0_0v (fun _ => activeSpan199) n13159_0_0t6
private theorem n13159_0_0j7 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13159_0_0v (by simp) n13159_0_0t7
private theorem n13159_0_0j8 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13159_0_0v (by simp) n13159_0_0t8
private theorem n13159_0_0j9 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13159_0_0v (by simp) n13159_0_0t9
private theorem n13159_0_0j4 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion214.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13159_valid endpointValue13160_valid endpointPass13159_4
private theorem n13159_0_0j10 : SpanFeatureComponent (atomOwner ⟨13159,by decide⟩) 199 (⟨1378513,1382400,by decide,by decide⟩ : ℚ) (⟨399,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion367.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13159_valid endpointValue13160_valid endpointPass13159_10
theorem atomReplay13159 : Numerics.SpanFeatureBounds (atomOwner ⟨13159,by decide⟩) (atomSpan ⟨13159,by decide⟩) (atomLeft ⟨13159,by decide⟩) (atomRight ⟨13159,by decide⟩) := by
  have hs : atomSpan ⟨13159,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13159,by decide⟩ = (⟨1378513,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13159,by decide⟩ = (⟨399,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13159_0_0j0
  · exact n13159_0_0j1
  · exact n13159_0_0j2
  · exact n13159_0_0j3
  · exact n13159_0_0j4
  · exact n13159_0_0j5
  · exact n13159_0_0j6
  · exact n13159_0_0j7
  · exact n13159_0_0j8
  · exact n13159_0_0j9
  · exact n13159_0_0j10
private theorem n13160_0_0j0 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13160_0_0v (by simp) n13160_0_0t0
private theorem n13160_0_0j1 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13160_0_0v (by simp) n13160_0_0t1
private theorem n13160_0_0j2 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13160_0_0v (by simp) n13160_0_0t2
private theorem n13160_0_0j3 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13160_0_0v (by simp) n13160_0_0t3
private theorem n13160_0_0j5 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13160_0_0v (by simp) n13160_0_0t5
private theorem n13160_0_0j6 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13160_0_0v (fun _ => activeSpan199) n13160_0_0t6
private theorem n13160_0_0j7 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13160_0_0v (by simp) n13160_0_0t7
private theorem n13160_0_0j8 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13160_0_0v (by simp) n13160_0_0t8
private theorem n13160_0_0j9 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13160_0_0v (by simp) n13160_0_0t9
private theorem n13160_0_0j4 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion215.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13160_valid endpointValue13161_valid endpointPass13160_4
private theorem n13160_0_0j10 : SpanFeatureComponent (atomOwner ⟨13160,by decide⟩) 199 (⟨399,400,by decide,by decide⟩ : ℚ) (⟨6899,6912,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion368.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13160_valid endpointValue13161_valid endpointPass13160_10
theorem atomReplay13160 : Numerics.SpanFeatureBounds (atomOwner ⟨13160,by decide⟩) (atomSpan ⟨13160,by decide⟩) (atomLeft ⟨13160,by decide⟩) (atomRight ⟨13160,by decide⟩) := by
  have hs : atomSpan ⟨13160,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13160,by decide⟩ = (⟨399,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13160,by decide⟩ = (⟨6899,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13160_0_0j0
  · exact n13160_0_0j1
  · exact n13160_0_0j2
  · exact n13160_0_0j3
  · exact n13160_0_0j4
  · exact n13160_0_0j5
  · exact n13160_0_0j6
  · exact n13160_0_0j7
  · exact n13160_0_0j8
  · exact n13160_0_0j9
  · exact n13160_0_0j10
private theorem n13161_0_0j0 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13161_0_0v (by simp) n13161_0_0t0
private theorem n13161_0_0j1 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13161_0_0v (by simp) n13161_0_0t1
private theorem n13161_0_0j2 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13161_0_0v (by simp) n13161_0_0t2
private theorem n13161_0_0j3 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13161_0_0v (by simp) n13161_0_0t3
private theorem n13161_0_0j5 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13161_0_0v (by simp) n13161_0_0t5
private theorem n13161_0_0j6 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13161_0_0v (fun _ => activeSpan199) n13161_0_0t6
private theorem n13161_0_0j7 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13161_0_0v (by simp) n13161_0_0t7
private theorem n13161_0_0j8 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13161_0_0v (by simp) n13161_0_0t8
private theorem n13161_0_0j9 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13161_0_0v (by simp) n13161_0_0t9
private theorem n13161_0_0j4 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion215.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue13161_valid endpointValue13162_valid endpointPass13161_4
private theorem n13161_0_0j10 : SpanFeatureComponent (atomOwner ⟨13161,by decide⟩) 199 (⟨6899,6912,by decide,by decide⟩ : ℚ) (⟨5393,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion368.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue13161_valid endpointValue13162_valid endpointPass13161_10
theorem atomReplay13161 : Numerics.SpanFeatureBounds (atomOwner ⟨13161,by decide⟩) (atomSpan ⟨13161,by decide⟩) (atomLeft ⟨13161,by decide⟩) (atomRight ⟨13161,by decide⟩) := by
  have hs : atomSpan ⟨13161,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13161,by decide⟩ = (⟨6899,6912,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13161,by decide⟩ = (⟨5393,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13161_0_0j0
  · exact n13161_0_0j1
  · exact n13161_0_0j2
  · exact n13161_0_0j3
  · exact n13161_0_0j4
  · exact n13161_0_0j5
  · exact n13161_0_0j6
  · exact n13161_0_0j7
  · exact n13161_0_0j8
  · exact n13161_0_0j9
  · exact n13161_0_0j10
private theorem n13162_0_0j0 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_0_0v (by simp) n13162_0_0t0
private theorem n13162_0_0j1 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_0_0v (by simp) n13162_0_0t1
private theorem n13162_0_0j2 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_0_0v (by simp) n13162_0_0t2
private theorem n13162_0_0j3 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_0_0v (by simp) n13162_0_0t3
private theorem n13162_0_0j5 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_0_0v (by simp) n13162_0_0t5
private theorem n13162_0_0j6 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13162_0_0v (fun _ => activeSpan199) n13162_0_0t6
private theorem n13162_0_0j7 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_0_0v (by simp) n13162_0_0t7
private theorem n13162_0_0j8 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_0_0v (by simp) n13162_0_0t8
private theorem n13162_0_0j9 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_0_0v (by simp) n13162_0_0t9
private theorem n13162_6_0j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨67022453,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_6_0v (by simp) n13162_6_0t4
private theorem n13162_6_0j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨67022453,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_6_0v (by simp) n13162_6_0t10
private theorem n13162_6_1j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨67022453,67108864,by decide,by decide⟩ : ℚ) (⟨5655068479,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_6_1v (by simp) n13162_6_1t4
private theorem n13162_6_1j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨67022453,67108864,by decide,by decide⟩ : ℚ) (⟨5655068479,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_6_1v (by simp) n13162_6_1t10
private theorem n13162_5_0j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨5655068479,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_6_0j4 n13162_6_1j4
private theorem n13162_5_0j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨5655068479,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_6_0j10 n13162_6_1j10
private theorem n13162_5_1j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5655068479,5662310400,by decide,by decide⟩ : ℚ) (⟨1047253,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_5_1v (by simp) n13162_5_1t4
private theorem n13162_5_1j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5655068479,5662310400,by decide,by decide⟩ : ℚ) (⟨1047253,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_5_1v (by simp) n13162_5_1t10
private theorem n13162_4_0j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1047253,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_5_0j4 n13162_5_1j4
private theorem n13162_4_0j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1047253,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_5_0j10 n13162_5_1j10
private theorem n13162_4_1j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨1047253,1048576,by decide,by decide⟩ : ℚ) (⟨88365007,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_4_1v (by simp) n13162_4_1t10
private theorem n13162_5_2j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨1047253,1048576,by decide,by decide⟩ : ℚ) (⟨226210541,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_5_2v (by simp) n13162_5_2t4
private theorem n13162_5_3j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨226210541,226492416,by decide,by decide⟩ : ℚ) (⟨88365007,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_5_3v (by simp) n13162_5_3t4
private theorem n13162_4_1j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨1047253,1048576,by decide,by decide⟩ : ℚ) (⟨88365007,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_5_2j4 n13162_5_3j4
private theorem n13162_3_0j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨88365007,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_4_0j4 n13162_4_1j4
private theorem n13162_3_0j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨88365007,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_4_0j10 n13162_4_1j10
private theorem n13162_3_1j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨88365007,88473600,by decide,by decide⟩ : ℚ) (⟨16365,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_3_1v (by simp) n13162_3_1t10
private theorem n13162_4_2j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨88365007,88473600,by decide,by decide⟩ : ℚ) (⟨706944133,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_4_2v (by simp) n13162_4_2t4
private theorem n13162_4_3j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨706944133,707788800,by decide,by decide⟩ : ℚ) (⟨16365,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_4_3v (by simp) n13162_4_3t4
private theorem n13162_3_1j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨88365007,88473600,by decide,by decide⟩ : ℚ) (⟨16365,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_4_2j4 n13162_4_3j4
private theorem n13162_2_0j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨16365,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_3_0j4 n13162_3_1j4
private theorem n13162_2_0j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨16365,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_3_0j10 n13162_3_1j10
private theorem n13162_2_1j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨16365,16384,by decide,by decide⟩ : ℚ) (⟨1380979,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_2_1v (by simp) n13162_2_1t10
private theorem n13162_3_2j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨16365,16384,by decide,by decide⟩ : ℚ) (⟨17675377,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_3_2v (by simp) n13162_3_2t4
private theorem n13162_3_3j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨17675377,17694720,by decide,by decide⟩ : ℚ) (⟨1380979,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_3_3v (by simp) n13162_3_3t4
private theorem n13162_2_1j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨16365,16384,by decide,by decide⟩ : ℚ) (⟨1380979,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_3_2j4 n13162_3_3j4
private theorem n13162_1_0j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1380979,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_2_0j4 n13162_2_1j4
private theorem n13162_1_0j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1380979,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_2_0j10 n13162_2_1j10
private theorem n13162_2_2j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨1380979,1382400,by decide,by decide⟩ : ℚ) (⟨11049229,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_2_2v (by simp) n13162_2_2t10
private theorem n13162_3_4j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨1380979,1382400,by decide,by decide⟩ : ℚ) (⟨3273641,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_3_4v (by simp) n13162_3_4t4
private theorem n13162_3_5j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨3273641,3276800,by decide,by decide⟩ : ℚ) (⟨11049229,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_3_5v (by simp) n13162_3_5t4
private theorem n13162_2_2j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨1380979,1382400,by decide,by decide⟩ : ℚ) (⟨11049229,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_3_4j4 n13162_3_5j4
private theorem n13162_3_6j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨11049229,11059200,by decide,by decide⟩ : ℚ) (⟨3535969,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_3_6v (by simp) n13162_3_6t10
private theorem n13162_4_12j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨11049229,11059200,by decide,by decide⟩ : ℚ) (⟨26191569,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_4_12v (by simp) n13162_4_12t4
private theorem n13162_4_13j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨26191569,26214400,by decide,by decide⟩ : ℚ) (⟨3535969,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_4_13v (by simp) n13162_4_13t4
private theorem n13162_3_6j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨11049229,11059200,by decide,by decide⟩ : ℚ) (⟨3535969,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_4_12j4 n13162_4_13j4
private theorem n13162_4_14j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨3535969,3538944,by decide,by decide⟩ : ℚ) (⟨707214961,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_4_14v (by simp) n13162_4_14t4
private theorem n13162_4_14j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨3535969,3538944,by decide,by decide⟩ : ℚ) (⟨707214961,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_4_14v (by simp) n13162_4_14t10
private theorem n13162_5_30j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨707214961,707788800,by decide,by decide⟩ : ℚ) (⟨5657803489,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_5_30v (by simp) n13162_5_30t4
private theorem n13162_5_30j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨707214961,707788800,by decide,by decide⟩ : ℚ) (⟨5657803489,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_5_30v (by simp) n13162_5_30t10
private theorem n13162_6_62j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5657803489,5662310400,by decide,by decide⟩ : ℚ) (⟨45262761409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_6_62v (by simp) n13162_6_62t4
private theorem n13162_6_62j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5657803489,5662310400,by decide,by decide⟩ : ℚ) (⟨45262761409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_6_62v (by simp) n13162_6_62t10
private theorem n13162_6_63j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨45262761409,45298483200,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_6_63v (by simp) n13162_6_63t4
private theorem n13162_6_63j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨45262761409,45298483200,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13162_6_63v (by simp) n13162_6_63t10
private theorem n13162_5_31j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5657803489,5662310400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_6_62j4 n13162_6_63j4
private theorem n13162_5_31j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5657803489,5662310400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_6_62j10 n13162_6_63j10
private theorem n13162_4_15j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨707214961,707788800,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_5_30j4 n13162_5_31j4
private theorem n13162_4_15j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨707214961,707788800,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_5_30j10 n13162_5_31j10
private theorem n13162_3_7j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨3535969,3538944,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_4_14j4 n13162_4_15j4
private theorem n13162_3_7j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨3535969,3538944,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_4_14j10 n13162_4_15j10
private theorem n13162_2_3j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨11049229,11059200,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_3_6j4 n13162_3_7j4
private theorem n13162_2_3j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨11049229,11059200,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_3_6j10 n13162_3_7j10
private theorem n13162_1_1j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨1380979,1382400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_2_2j4 n13162_2_3j4
private theorem n13162_1_1j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨1380979,1382400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_2_2j10 n13162_2_3j10
private theorem n13162_0_0j4 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13162_1_0j4 n13162_1_1j4
private theorem n13162_0_0j10 : SpanFeatureComponent (atomOwner ⟨13162,by decide⟩) 199 (⟨5393,5400,by decide,by decide⟩ : ℚ) (⟨1279,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13162_1_0j10 n13162_1_1j10
theorem atomReplay13162 : Numerics.SpanFeatureBounds (atomOwner ⟨13162,by decide⟩) (atomSpan ⟨13162,by decide⟩) (atomLeft ⟨13162,by decide⟩) (atomRight ⟨13162,by decide⟩) := by
  have hs : atomSpan ⟨13162,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13162,by decide⟩ = (⟨5393,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13162,by decide⟩ = (⟨1279,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13162_0_0j0
  · exact n13162_0_0j1
  · exact n13162_0_0j2
  · exact n13162_0_0j3
  · exact n13162_0_0j4
  · exact n13162_0_0j5
  · exact n13162_0_0j6
  · exact n13162_0_0j7
  · exact n13162_0_0j8
  · exact n13162_0_0j9
  · exact n13162_0_0j10
private theorem n13163_0_0j0 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_0_0v (by simp) n13163_0_0t0
private theorem n13163_0_0j1 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_0_0v (by simp) n13163_0_0t1
private theorem n13163_0_0j2 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_0_0v (by simp) n13163_0_0t2
private theorem n13163_0_0j3 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_0_0v (by simp) n13163_0_0t3
private theorem n13163_0_0j5 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_0_0v (by simp) n13163_0_0t5
private theorem n13163_0_0j6 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13163_0_0v (fun _ => activeSpan199) n13163_0_0t6
private theorem n13163_0_0j7 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_0_0v (by simp) n13163_0_0t7
private theorem n13163_0_0j8 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_0_0v (by simp) n13163_0_0t8
private theorem n13163_0_0j9 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_0_0v (by simp) n13163_0_0t9
private theorem n13163_6_0j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨45263424959,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_6_0v (by simp) n13163_6_0t4
private theorem n13163_6_0j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨45263424959,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_6_0v (by simp) n13163_6_0t10
private theorem n13163_6_1j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨45263424959,45298483200,by decide,by decide⟩ : ℚ) (⟨226318775,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_6_1v (by simp) n13163_6_1t4
private theorem n13163_6_1j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨45263424959,45298483200,by decide,by decide⟩ : ℚ) (⟨226318775,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_6_1v (by simp) n13163_6_1t10
private theorem n13163_5_0j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨226318775,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_6_0j4 n13163_6_1j4
private theorem n13163_5_0j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨226318775,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_6_0j10 n13163_6_1j10
private theorem n13163_5_1j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨226318775,226492416,by decide,by decide⟩ : ℚ) (⟨707256431,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_5_1v (by simp) n13163_5_1t4
private theorem n13163_5_1j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨226318775,226492416,by decide,by decide⟩ : ℚ) (⟨707256431,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_5_1v (by simp) n13163_5_1t10
private theorem n13163_4_0j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨707256431,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_5_0j4 n13163_5_1j4
private theorem n13163_4_0j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨707256431,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_5_0j10 n13163_5_1j10
private theorem n13163_4_1j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨707256431,707788800,by decide,by decide⟩ : ℚ) (⟨88409591,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_4_1v (by simp) n13163_4_1t4
private theorem n13163_4_1j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨707256431,707788800,by decide,by decide⟩ : ℚ) (⟨88409591,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_4_1v (by simp) n13163_4_1t10
private theorem n13163_3_0j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨88409591,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_4_0j4 n13163_4_1j4
private theorem n13163_3_0j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨88409591,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_4_0j10 n13163_4_1j10
private theorem n13163_3_1j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨88409591,88473600,by decide,by decide⟩ : ℚ) (⟨11051819,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_3_1v (by simp) n13163_3_1t10
private theorem n13163_4_2j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨88409591,88473600,by decide,by decide⟩ : ℚ) (⟨1047847,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_4_2v (by simp) n13163_4_2t4
private theorem n13163_4_3j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1047847,1048576,by decide,by decide⟩ : ℚ) (⟨11051819,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_4_3v (by simp) n13163_4_3t4
private theorem n13163_3_1j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨88409591,88473600,by decide,by decide⟩ : ℚ) (⟨11051819,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_4_2j4 n13163_4_3j4
private theorem n13163_2_0j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨11051819,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_3_0j4 n13163_3_1j4
private theorem n13163_2_0j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨11051819,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_3_0j10 n13163_3_1j10
private theorem n13163_2_1j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨11051819,11059200,by decide,by decide⟩ : ℚ) (⟨55265,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_2_1v (by simp) n13163_2_1t10
private theorem n13163_3_2j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨11051819,11059200,by decide,by decide⟩ : ℚ) (⟨3274791,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_3_2v (by simp) n13163_3_2t4
private theorem n13163_3_3j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨3274791,3276800,by decide,by decide⟩ : ℚ) (⟨55265,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_3_3v (by simp) n13163_3_3t4
private theorem n13163_2_1j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨11051819,11059200,by decide,by decide⟩ : ℚ) (⟨55265,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_3_2j4 n13163_3_3j4
private theorem n13163_1_0j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨55265,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_2_0j4 n13163_2_1j4
private theorem n13163_1_0j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨55265,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_2_0j10 n13163_2_1j10
private theorem n13163_2_2j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨55265,55296,by decide,by decide⟩ : ℚ) (⟨409411,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_2_2v (by simp) n13163_2_2t4
private theorem n13163_2_2j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨55265,55296,by decide,by decide⟩ : ℚ) (⟨409411,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_2_2v (by simp) n13163_2_2t10
private theorem n13163_3_6j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨409411,409600,by decide,by decide⟩ : ℚ) (⟨88436897,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_3_6v (by simp) n13163_3_6t4
private theorem n13163_3_6j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨409411,409600,by decide,by decide⟩ : ℚ) (⟨88436897,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_3_6v (by simp) n13163_3_6t10
private theorem n13163_4_14j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨88436897,88473600,by decide,by decide⟩ : ℚ) (⟨5240823,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_4_14v (by simp) n13163_4_14t4
private theorem n13163_4_14j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨88436897,88473600,by decide,by decide⟩ : ℚ) (⟨5240823,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_4_14v (by simp) n13163_4_14t10
private theorem n13163_5_30j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨5240823,5242880,by decide,by decide⟩ : ℚ) (⟨226406057,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_5_30v (by simp) n13163_5_30t4
private theorem n13163_5_30j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨5240823,5242880,by decide,by decide⟩ : ℚ) (⟨226406057,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_5_30v (by simp) n13163_5_30t10
private theorem n13163_6_62j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨226406057,226492416,by decide,by decide⟩ : ℚ) (⟨1677091091,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_6_62v (by simp) n13163_6_62t4
private theorem n13163_6_62j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨226406057,226492416,by decide,by decide⟩ : ℚ) (⟨1677091091,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_6_62v (by simp) n13163_6_62t10
private theorem n13163_6_63j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1677091091,1677721600,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_6_63v (by simp) n13163_6_63t4
private theorem n13163_6_63j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1677091091,1677721600,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13163_6_63v (by simp) n13163_6_63t10
private theorem n13163_5_31j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨226406057,226492416,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_6_62j4 n13163_6_63j4
private theorem n13163_5_31j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨226406057,226492416,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_6_62j10 n13163_6_63j10
private theorem n13163_4_15j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨5240823,5242880,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_5_30j4 n13163_5_31j4
private theorem n13163_4_15j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨5240823,5242880,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_5_30j10 n13163_5_31j10
private theorem n13163_3_7j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨88436897,88473600,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_4_14j4 n13163_4_15j4
private theorem n13163_3_7j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨88436897,88473600,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_4_14j10 n13163_4_15j10
private theorem n13163_2_3j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨409411,409600,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_3_6j4 n13163_3_7j4
private theorem n13163_2_3j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨409411,409600,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_3_6j10 n13163_3_7j10
private theorem n13163_1_1j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨55265,55296,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_2_2j4 n13163_2_3j4
private theorem n13163_1_1j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨55265,55296,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_2_2j10 n13163_2_3j10
private theorem n13163_0_0j4 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13163_1_0j4 n13163_1_1j4
private theorem n13163_0_0j10 : SpanFeatureComponent (atomOwner ⟨13163,by decide⟩) 199 (⟨1279,1280,by decide,by decide⟩ : ℚ) (⟨2699,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13163_1_0j10 n13163_1_1j10
theorem atomReplay13163 : Numerics.SpanFeatureBounds (atomOwner ⟨13163,by decide⟩) (atomSpan ⟨13163,by decide⟩) (atomLeft ⟨13163,by decide⟩) (atomRight ⟨13163,by decide⟩) := by
  have hs : atomSpan ⟨13163,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13163,by decide⟩ = (⟨1279,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13163,by decide⟩ = (⟨2699,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13163_0_0j0
  · exact n13163_0_0j1
  · exact n13163_0_0j2
  · exact n13163_0_0j3
  · exact n13163_0_0j4
  · exact n13163_0_0j5
  · exact n13163_0_0j6
  · exact n13163_0_0j7
  · exact n13163_0_0j8
  · exact n13163_0_0j9
  · exact n13163_0_0j10
private theorem n13164_0_0j0 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_0_0v (by simp) n13164_0_0t0
private theorem n13164_0_0j1 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_0_0v (by simp) n13164_0_0t1
private theorem n13164_0_0j2 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_0_0v (by simp) n13164_0_0t2
private theorem n13164_0_0j3 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_0_0v (by simp) n13164_0_0t3
private theorem n13164_0_0j5 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_0_0v (by simp) n13164_0_0t5
private theorem n13164_0_0j6 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13164_0_0v (fun _ => activeSpan199) n13164_0_0t6
private theorem n13164_0_0j7 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_0_0v (by simp) n13164_0_0t7
private theorem n13164_0_0j8 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_0_0v (by simp) n13164_0_0t8
private theorem n13164_0_0j9 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_0_0v (by simp) n13164_0_0t9
private theorem n13164_6_0j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨1811278039,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_6_0v (by simp) n13164_6_0t4
private theorem n13164_6_0j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨1811278039,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_6_0v (by simp) n13164_6_0t10
private theorem n13164_6_1j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨1811278039,1811939328,by decide,by decide⟩ : ℚ) (⟨209639789,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_6_1v (by simp) n13164_6_1t4
private theorem n13164_6_1j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨1811278039,1811939328,by decide,by decide⟩ : ℚ) (⟨209639789,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_6_1v (by simp) n13164_6_1t10
private theorem n13164_5_0j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨209639789,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_6_0j4 n13164_6_1j4
private theorem n13164_5_0j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨209639789,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_6_0j10 n13164_6_1j10
private theorem n13164_5_1j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨209639789,209715200,by decide,by decide⟩ : ℚ) (⟨707541823,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_5_1v (by simp) n13164_5_1t4
private theorem n13164_5_1j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨209639789,209715200,by decide,by decide⟩ : ℚ) (⟨707541823,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_5_1v (by simp) n13164_5_1t10
private theorem n13164_4_0j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨707541823,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_5_0j4 n13164_5_1j4
private theorem n13164_4_0j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨707541823,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_5_0j10 n13164_5_1j10
private theorem n13164_4_1j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨707541823,707788800,by decide,by decide⟩ : ℚ) (⟨131029,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_4_1v (by simp) n13164_4_1t4
private theorem n13164_4_1j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨707541823,707788800,by decide,by decide⟩ : ℚ) (⟨131029,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_4_1v (by simp) n13164_4_1t10
private theorem n13164_3_0j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨131029,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_4_0j4 n13164_4_1j4
private theorem n13164_3_0j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨131029,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_4_0j10 n13164_4_1j10
private theorem n13164_3_1j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨131029,131072,by decide,by decide⟩ : ℚ) (⟨2211203,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_3_1v (by simp) n13164_3_1t10
private theorem n13164_4_2j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨131029,131072,by decide,by decide⟩ : ℚ) (⟨707570981,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_4_2v (by simp) n13164_4_2t4
private theorem n13164_4_3j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨707570981,707788800,by decide,by decide⟩ : ℚ) (⟨2211203,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_4_3v (by simp) n13164_4_3t4
private theorem n13164_3_1j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨131029,131072,by decide,by decide⟩ : ℚ) (⟨2211203,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_4_2j4 n13164_4_3j4
private theorem n13164_2_0j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨2211203,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_3_0j4 n13164_3_1j4
private theorem n13164_2_0j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨2211203,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_3_0j10 n13164_3_1j10
private theorem n13164_2_1j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2211203,2211840,by decide,by decide⟩ : ℚ) (⟨51189,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_2_1v (by simp) n13164_2_1t10
private theorem n13164_3_2j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2211203,2211840,by decide,by decide⟩ : ℚ) (⟨88451461,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_3_2v (by simp) n13164_3_2t4
private theorem n13164_3_3j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨88451461,88473600,by decide,by decide⟩ : ℚ) (⟨51189,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_3_3v (by simp) n13164_3_3t4
private theorem n13164_2_1j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2211203,2211840,by decide,by decide⟩ : ℚ) (⟨51189,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_3_2j4 n13164_3_3j4
private theorem n13164_1_0j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨51189,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_2_0j4 n13164_2_1j4
private theorem n13164_1_0j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨51189,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_2_0j10 n13164_2_1j10
private theorem n13164_2_2j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨51189,51200,by decide,by decide⟩ : ℚ) (⟨442301,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_2_2v (by simp) n13164_2_2t4
private theorem n13164_2_2j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨51189,51200,by decide,by decide⟩ : ℚ) (⟨442301,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_2_2v (by simp) n13164_2_2t10
private theorem n13164_3_6j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨442301,442368,by decide,by decide⟩ : ℚ) (⟨655279,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_3_6v (by simp) n13164_3_6t4
private theorem n13164_3_6j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨442301,442368,by decide,by decide⟩ : ℚ) (⟨655279,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_3_6v (by simp) n13164_3_6t10
private theorem n13164_4_14j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨655279,655360,by decide,by decide⟩ : ℚ) (⟨707710481,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_4_14v (by simp) n13164_4_14t4
private theorem n13164_4_14j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨655279,655360,by decide,by decide⟩ : ℚ) (⟨707710481,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_4_14v (by simp) n13164_4_14t10
private theorem n13164_5_30j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨707710481,707788800,by decide,by decide⟩ : ℚ) (⟨209693299,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_5_30v (by simp) n13164_5_30t4
private theorem n13164_5_30j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨707710481,707788800,by decide,by decide⟩ : ℚ) (⟨209693299,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_5_30v (by simp) n13164_5_30t10
private theorem n13164_6_62j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨209693299,209715200,by decide,by decide⟩ : ℚ) (⟨1811755625,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_6_62v (by simp) n13164_6_62t4
private theorem n13164_6_62j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨209693299,209715200,by decide,by decide⟩ : ℚ) (⟨1811755625,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_6_62v (by simp) n13164_6_62t10
private theorem n13164_6_63j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨1811755625,1811939328,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_6_63v (by simp) n13164_6_63t4
private theorem n13164_6_63j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨1811755625,1811939328,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13164_6_63v (by simp) n13164_6_63t10
private theorem n13164_5_31j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨209693299,209715200,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_6_62j4 n13164_6_63j4
private theorem n13164_5_31j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨209693299,209715200,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_6_62j10 n13164_6_63j10
private theorem n13164_4_15j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨707710481,707788800,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_5_30j4 n13164_5_31j4
private theorem n13164_4_15j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨707710481,707788800,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_5_30j10 n13164_5_31j10
private theorem n13164_3_7j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨655279,655360,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_4_14j4 n13164_4_15j4
private theorem n13164_3_7j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨655279,655360,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_4_14j10 n13164_4_15j10
private theorem n13164_2_3j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨442301,442368,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_3_6j4 n13164_3_7j4
private theorem n13164_2_3j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨442301,442368,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_3_6j10 n13164_3_7j10
private theorem n13164_1_1j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨51189,51200,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_2_2j4 n13164_2_3j4
private theorem n13164_1_1j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨51189,51200,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_2_2j10 n13164_2_3j10
private theorem n13164_0_0j4 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13164_1_0j4 n13164_1_1j4
private theorem n13164_0_0j10 : SpanFeatureComponent (atomOwner ⟨13164,by decide⟩) 199 (⟨2699,2700,by decide,by decide⟩ : ℚ) (⟨172783,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13164_1_0j10 n13164_1_1j10
theorem atomReplay13164 : Numerics.SpanFeatureBounds (atomOwner ⟨13164,by decide⟩) (atomSpan ⟨13164,by decide⟩) (atomLeft ⟨13164,by decide⟩) (atomRight ⟨13164,by decide⟩) := by
  have hs : atomSpan ⟨13164,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13164,by decide⟩ = (⟨2699,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13164,by decide⟩ = (⟨172783,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13164_0_0j0
  · exact n13164_0_0j1
  · exact n13164_0_0j2
  · exact n13164_0_0j3
  · exact n13164_0_0j4
  · exact n13164_0_0j5
  · exact n13164_0_0j6
  · exact n13164_0_0j7
  · exact n13164_0_0j8
  · exact n13164_0_0j9
  · exact n13164_0_0j10
private theorem n13165_0_0j0 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_0_0v (by simp) n13165_0_0t0
private theorem n13165_0_0j1 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_0_0v (by simp) n13165_0_0t1
private theorem n13165_0_0j2 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_0_0v (by simp) n13165_0_0t2
private theorem n13165_0_0j3 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_0_0v (by simp) n13165_0_0t3
private theorem n13165_0_0j5 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_0_0v (by simp) n13165_0_0t5
private theorem n13165_0_0j6 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13165_0_0v (fun _ => activeSpan199) n13165_0_0t6
private theorem n13165_0_0j7 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_0_0v (by simp) n13165_0_0t7
private theorem n13165_0_0j8 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_0_0v (by simp) n13165_0_0t8
private theorem n13165_0_0j9 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_0_0v (by simp) n13165_0_0t9
private theorem n13165_5_0j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨1677561517,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_5_0v (by simp) n13165_5_0t4
private theorem n13165_5_0j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨1677561517,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_5_0v (by simp) n13165_5_0t10
private theorem n13165_5_1j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨1677561517,1677721600,by decide,by decide⟩ : ℚ) (⟨1132357331,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_5_1v (by simp) n13165_5_1t4
private theorem n13165_5_1j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨1677561517,1677721600,by decide,by decide⟩ : ℚ) (⟨1132357331,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_5_1v (by simp) n13165_5_1t10
private theorem n13165_4_0j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨1132357331,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13165_5_0j4 n13165_5_1j4
private theorem n13165_4_0j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨1132357331,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13165_5_0j10 n13165_5_1j10
private theorem n13165_4_1j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨1132357331,1132462080,by decide,by decide⟩ : ℚ) (⟨1048485,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_4_1v (by simp) n13165_4_1t4
private theorem n13165_4_1j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨1132357331,1132462080,by decide,by decide⟩ : ℚ) (⟨1048485,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_4_1v (by simp) n13165_4_1t10
private theorem n13165_3_0j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨1048485,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13165_4_0j4 n13165_4_1j4
private theorem n13165_3_0j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨1048485,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13165_4_0j10 n13165_4_1j10
private theorem n13165_3_1j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨1048485,1048576,by decide,by decide⟩ : ℚ) (⟨88466887,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_3_1v (by simp) n13165_3_1t4
private theorem n13165_3_1j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨1048485,1048576,by decide,by decide⟩ : ℚ) (⟨88466887,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_3_1v (by simp) n13165_3_1t10
private theorem n13165_2_0j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨88466887,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13165_3_0j4 n13165_3_1j4
private theorem n13165_2_0j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨88466887,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13165_3_0j10 n13165_3_1j10
private theorem n13165_2_1j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨88466887,88473600,by decide,by decide⟩ : ℚ) (⟨409577,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_2_1v (by simp) n13165_2_1t4
private theorem n13165_2_1j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨88466887,88473600,by decide,by decide⟩ : ℚ) (⟨409577,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_2_1v (by simp) n13165_2_1t10
private theorem n13165_1_0j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨409577,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13165_2_0j4 n13165_2_1j4
private theorem n13165_1_0j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨409577,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13165_2_0j10 n13165_2_1j10
private theorem n13165_2_2j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨409577,409600,by decide,by decide⟩ : ℚ) (⟨3538805,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_2_2v (by simp) n13165_2_2t4
private theorem n13165_2_2j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨409577,409600,by decide,by decide⟩ : ℚ) (⟨3538805,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_2_2v (by simp) n13165_2_2t10
private theorem n13165_3_6j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨3538805,3538944,by decide,by decide⟩ : ℚ) (⟨26213563,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_3_6v (by simp) n13165_3_6t4
private theorem n13165_3_6j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨3538805,3538944,by decide,by decide⟩ : ℚ) (⟨26213563,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_3_6v (by simp) n13165_3_6t10
private theorem n13165_4_14j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨26213563,26214400,by decide,by decide⟩ : ℚ) (⟨5662148849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_4_14v (by simp) n13165_4_14t4
private theorem n13165_4_14j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨26213563,26214400,by decide,by decide⟩ : ℚ) (⟨5662148849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_4_14v (by simp) n13165_4_14t10
private theorem n13165_5_30j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨5662148849,5662310400,by decide,by decide⟩ : ℚ) (⟨1677676467,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_5_30v (by simp) n13165_5_30t4
private theorem n13165_5_30j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨5662148849,5662310400,by decide,by decide⟩ : ℚ) (⟨1677676467,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_5_30v (by simp) n13165_5_30t10
private theorem n13165_5_31j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨1677676467,1677721600,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_5_31v (by simp) n13165_5_31t4
private theorem n13165_5_31j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨1677676467,1677721600,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13165_5_31v (by simp) n13165_5_31t10
private theorem n13165_4_15j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨5662148849,5662310400,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13165_5_30j4 n13165_5_31j4
private theorem n13165_4_15j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨5662148849,5662310400,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13165_5_30j10 n13165_5_31j10
private theorem n13165_3_7j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨26213563,26214400,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13165_4_14j4 n13165_4_15j4
private theorem n13165_3_7j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨26213563,26214400,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13165_4_14j10 n13165_4_15j10
private theorem n13165_2_3j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨3538805,3538944,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13165_3_6j4 n13165_3_7j4
private theorem n13165_2_3j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨3538805,3538944,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13165_3_6j10 n13165_3_7j10
private theorem n13165_1_1j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨409577,409600,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13165_2_2j4 n13165_2_3j4
private theorem n13165_1_1j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨409577,409600,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13165_2_2j10 n13165_2_3j10
private theorem n13165_0_0j4 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13165_1_0j4 n13165_1_1j4
private theorem n13165_0_0j10 : SpanFeatureComponent (atomOwner ⟨13165,by decide⟩) 199 (⟨172783,172800,by decide,by decide⟩ : ℚ) (⟨276473,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13165_1_0j10 n13165_1_1j10
theorem atomReplay13165 : Numerics.SpanFeatureBounds (atomOwner ⟨13165,by decide⟩) (atomSpan ⟨13165,by decide⟩) (atomLeft ⟨13165,by decide⟩) (atomRight ⟨13165,by decide⟩) := by
  have hs : atomSpan ⟨13165,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13165,by decide⟩ = (⟨172783,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13165,by decide⟩ = (⟨276473,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13165_0_0j0
  · exact n13165_0_0j1
  · exact n13165_0_0j2
  · exact n13165_0_0j3
  · exact n13165_0_0j4
  · exact n13165_0_0j5
  · exact n13165_0_0j6
  · exact n13165_0_0j7
  · exact n13165_0_0j8
  · exact n13165_0_0j9
  · exact n13165_0_0j10
private theorem n13166_0_0j0 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_0_0v (by simp) n13166_0_0t0
private theorem n13166_0_0j1 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_0_0v (by simp) n13166_0_0t1
private theorem n13166_0_0j2 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_0_0v (by simp) n13166_0_0t2
private theorem n13166_0_0j3 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_0_0v (by simp) n13166_0_0t3
private theorem n13166_0_0j5 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_0_0v (by simp) n13166_0_0t5
private theorem n13166_0_0j6 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes199) n13166_0_0v (fun _ => activeSpan199) n13166_0_0t6
private theorem n13166_0_0j7 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_0_0v (by simp) n13166_0_0t7
private theorem n13166_0_0j8 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_0_0v (by simp) n13166_0_0t8
private theorem n13166_0_0j9 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_0_0v (by simp) n13166_0_0t9
private theorem n13166_5_0j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨45297405919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_5_0v (by simp) n13166_5_0t4
private theorem n13166_5_0j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨45297405919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_5_0v (by simp) n13166_5_0t10
private theorem n13166_5_1j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨45297405919,45298483200,by decide,by decide⟩ : ℚ) (⟨8388421,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_5_1v (by simp) n13166_5_1t4
private theorem n13166_5_1j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨45297405919,45298483200,by decide,by decide⟩ : ℚ) (⟨8388421,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_5_1v (by simp) n13166_5_1t10
private theorem n13166_4_0j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨8388421,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13166_5_0j4 n13166_5_1j4
private theorem n13166_4_0j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨8388421,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13166_5_0j10 n13166_5_1j10
private theorem n13166_4_1j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨8388421,8388608,by decide,by decide⟩ : ℚ) (⟨707775031,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_4_1v (by simp) n13166_4_1t4
private theorem n13166_4_1j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨8388421,8388608,by decide,by decide⟩ : ℚ) (⟨707775031,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_4_1v (by simp) n13166_4_1t10
private theorem n13166_3_0j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨707775031,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13166_4_0j4 n13166_4_1j4
private theorem n13166_3_0j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨707775031,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13166_4_0j10 n13166_4_1j10
private theorem n13166_3_1j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨707775031,707788800,by decide,by decide⟩ : ℚ) (⟨3276753,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_3_1v (by simp) n13166_3_1t4
private theorem n13166_3_1j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨707775031,707788800,by decide,by decide⟩ : ℚ) (⟨3276753,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_3_1v (by simp) n13166_3_1t10
private theorem n13166_2_0j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨3276753,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13166_3_0j4 n13166_3_1j4
private theorem n13166_2_0j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨3276753,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13166_3_0j10 n13166_3_1j10
private theorem n13166_2_1j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨3276753,3276800,by decide,by decide⟩ : ℚ) (⟨11059129,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_2_1v (by simp) n13166_2_1t4
private theorem n13166_2_1j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨3276753,3276800,by decide,by decide⟩ : ℚ) (⟨11059129,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_2_1v (by simp) n13166_2_1t10
private theorem n13166_1_0j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨11059129,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13166_2_0j4 n13166_2_1j4
private theorem n13166_1_0j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨11059129,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13166_2_0j10 n13166_2_1j10
private theorem n13166_1_1j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨11059129,11059200,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_1_1v (by simp) n13166_1_1t4
private theorem n13166_1_1j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨11059129,11059200,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13166_1_1v (by simp) n13166_1_1t10
private theorem n13166_0_0j4 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  spanFeatureComponent_join n13166_1_0j4 n13166_1_1j4
private theorem n13166_0_0j10 : SpanFeatureComponent (atomOwner ⟨13166,by decide⟩) 199 (⟨276473,276480,by decide,by decide⟩ : ℚ) (⟨1,1,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n13166_1_0j10 n13166_1_1j10
theorem atomReplay13166 : Numerics.SpanFeatureBounds (atomOwner ⟨13166,by decide⟩) (atomSpan ⟨13166,by decide⟩) (atomLeft ⟨13166,by decide⟩) (atomRight ⟨13166,by decide⟩) := by
  have hs : atomSpan ⟨13166,by decide⟩ = 199 := by decide +kernel
  have hl : atomLeft ⟨13166,by decide⟩ = (⟨276473,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13166,by decide⟩ = (⟨1,1,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13166_0_0j0
  · exact n13166_0_0j1
  · exact n13166_0_0j2
  · exact n13166_0_0j3
  · exact n13166_0_0j4
  · exact n13166_0_0j5
  · exact n13166_0_0j6
  · exact n13166_0_0j7
  · exact n13166_0_0j8
  · exact n13166_0_0j9
  · exact n13166_0_0j10

theorem replayPart411 : CoversIndices AtomReplayed 13152 13167 := by
  refine coversIndices_of_fin (P := AtomReplayed) 13152 15 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay13152
  · intro h
    exact atomReplay13153
  · intro h
    exact atomReplay13154
  · intro h
    exact atomReplay13155
  · intro h
    exact atomReplay13156
  · intro h
    exact atomReplay13157
  · intro h
    exact atomReplay13158
  · intro h
    exact atomReplay13159
  · intro h
    exact atomReplay13160
  · intro h
    exact atomReplay13161
  · intro h
    exact atomReplay13162
  · intro h
    exact atomReplay13163
  · intro h
    exact atomReplay13164
  · intro h
    exact atomReplay13165
  · intro h
    exact atomReplay13166
end Frankl.CertificateFeature
