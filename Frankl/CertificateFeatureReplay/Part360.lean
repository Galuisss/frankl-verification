import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part360
import Frankl.CertificateFeatureReplay.Part358
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11520_0_0j0 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11520_0_0v (by simp) n11520_0_0t0
private theorem n11520_0_0j1 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11520_0_0v (by simp) n11520_0_0t1
private theorem n11520_0_0j2 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11520_0_0v (by simp) n11520_0_0t2
private theorem n11520_0_0j3 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11520_0_0v (by simp) n11520_0_0t3
private theorem n11520_0_0j5 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11520_0_0v (by simp) n11520_0_0t5
private theorem n11520_0_0j6 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11520_0_0v (fun _ => activeSpan139) n11520_0_0t6
private theorem n11520_0_0j7 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11520_0_0v (by simp) n11520_0_0t7
private theorem n11520_0_0j8 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11520_0_0v (by simp) n11520_0_0t8
private theorem n11520_0_0j9 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11520_0_0v (by simp) n11520_0_0t9
private theorem n11520_0_0j4 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11520_valid endpointValue11521_valid endpointPass11520_4
private theorem n11520_0_0j10 : SpanFeatureComponent (atomOwner ⟨11520,by decide⟩) 139 (⟨1545109,2211840,by decide,by decide⟩ : ℚ) (⟨29300593,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11520_valid endpointValue11521_valid endpointPass11520_10
theorem atomReplay11520 : Numerics.SpanFeatureBounds (atomOwner ⟨11520,by decide⟩) (atomSpan ⟨11520,by decide⟩) (atomLeft ⟨11520,by decide⟩) (atomRight ⟨11520,by decide⟩) := by
  have hs : atomSpan ⟨11520,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11520,by decide⟩ = (⟨1545109,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11520,by decide⟩ = (⟨29300593,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11520_0_0j0
  · exact n11520_0_0j1
  · exact n11520_0_0j2
  · exact n11520_0_0j3
  · exact n11520_0_0j4
  · exact n11520_0_0j5
  · exact n11520_0_0j6
  · exact n11520_0_0j7
  · exact n11520_0_0j8
  · exact n11520_0_0j9
  · exact n11520_0_0j10
private theorem n11521_0_0j0 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11521_0_0v (by simp) n11521_0_0t0
private theorem n11521_0_0j1 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11521_0_0v (by simp) n11521_0_0t1
private theorem n11521_0_0j2 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11521_0_0v (by simp) n11521_0_0t2
private theorem n11521_0_0j3 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11521_0_0v (by simp) n11521_0_0t3
private theorem n11521_0_0j5 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11521_0_0v (by simp) n11521_0_0t5
private theorem n11521_0_0j6 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11521_0_0v (fun _ => activeSpan139) n11521_0_0t6
private theorem n11521_0_0j7 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11521_0_0v (by simp) n11521_0_0t7
private theorem n11521_0_0j8 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11521_0_0v (by simp) n11521_0_0t8
private theorem n11521_0_0j9 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11521_0_0v (by simp) n11521_0_0t9
private theorem n11521_0_0j4 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11521_valid endpointValue11522_valid endpointPass11521_4
private theorem n11521_0_0j10 : SpanFeatureComponent (atomOwner ⟨11521,by decide⟩) 139 (⟨29300593,41943040,by decide,by decide⟩ : ℚ) (⟨494460091,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11521_valid endpointValue11522_valid endpointPass11521_10
theorem atomReplay11521 : Numerics.SpanFeatureBounds (atomOwner ⟨11521,by decide⟩) (atomSpan ⟨11521,by decide⟩) (atomLeft ⟨11521,by decide⟩) (atomRight ⟨11521,by decide⟩) := by
  have hs : atomSpan ⟨11521,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11521,by decide⟩ = (⟨29300593,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11521,by decide⟩ = (⟨494460091,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11521_0_0j0
  · exact n11521_0_0j1
  · exact n11521_0_0j2
  · exact n11521_0_0j3
  · exact n11521_0_0j4
  · exact n11521_0_0j5
  · exact n11521_0_0j6
  · exact n11521_0_0j7
  · exact n11521_0_0j8
  · exact n11521_0_0j9
  · exact n11521_0_0j10
private theorem n11522_0_0j0 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11522_0_0v (by simp) n11522_0_0t0
private theorem n11522_0_0j1 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11522_0_0v (by simp) n11522_0_0t1
private theorem n11522_0_0j2 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11522_0_0v (by simp) n11522_0_0t2
private theorem n11522_0_0j3 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11522_0_0v (by simp) n11522_0_0t3
private theorem n11522_0_0j5 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11522_0_0v (by simp) n11522_0_0t5
private theorem n11522_0_0j6 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11522_0_0v (fun _ => activeSpan139) n11522_0_0t6
private theorem n11522_0_0j7 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11522_0_0v (by simp) n11522_0_0t7
private theorem n11522_0_0j8 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11522_0_0v (by simp) n11522_0_0t8
private theorem n11522_0_0j9 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11522_0_0v (by simp) n11522_0_0t9
private theorem n11522_0_0j4 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11522_valid endpointValue11523_valid endpointPass11522_4
private theorem n11522_0_0j10 : SpanFeatureComponent (atomOwner ⟨11522,by decide⟩) 139 (⟨494460091,707788800,by decide,by decide⟩ : ℚ) (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11522_valid endpointValue11523_valid endpointPass11522_10
theorem atomReplay11522 : Numerics.SpanFeatureBounds (atomOwner ⟨11522,by decide⟩) (atomSpan ⟨11522,by decide⟩) (atomLeft ⟨11522,by decide⟩) (atomRight ⟨11522,by decide⟩) := by
  have hs : atomSpan ⟨11522,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11522,by decide⟩ = (⟨494460091,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11522,by decide⟩ = (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11522_0_0j0
  · exact n11522_0_0j1
  · exact n11522_0_0j2
  · exact n11522_0_0j3
  · exact n11522_0_0j4
  · exact n11522_0_0j5
  · exact n11522_0_0j6
  · exact n11522_0_0j7
  · exact n11522_0_0j8
  · exact n11522_0_0j9
  · exact n11522_0_0j10
private theorem n11523_0_0j0 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11523_0_0v (by simp) n11523_0_0t0
private theorem n11523_0_0j1 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11523_0_0v (by simp) n11523_0_0t1
private theorem n11523_0_0j2 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11523_0_0v (by simp) n11523_0_0t2
private theorem n11523_0_0j3 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11523_0_0v (by simp) n11523_0_0t3
private theorem n11523_0_0j5 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11523_0_0v (by simp) n11523_0_0t5
private theorem n11523_0_0j6 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11523_0_0v (fun _ => activeSpan139) n11523_0_0t6
private theorem n11523_0_0j7 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11523_0_0v (by simp) n11523_0_0t7
private theorem n11523_0_0j8 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11523_0_0v (by simp) n11523_0_0t8
private theorem n11523_0_0j9 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11523_0_0v (by simp) n11523_0_0t9
private theorem n11523_0_0j4 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11523_valid endpointValue11524_valid endpointPass11523_4
private theorem n11523_0_0j10 : SpanFeatureComponent (atomOwner ⟨11523,by decide⟩) 139 (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) (⟨2289283,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11523_valid endpointValue11524_valid endpointPass11523_10
theorem atomReplay11523 : Numerics.SpanFeatureBounds (atomOwner ⟨11523,by decide⟩) (atomSpan ⟨11523,by decide⟩) (atomLeft ⟨11523,by decide⟩) (atomRight ⟨11523,by decide⟩) := by
  have hs : atomSpan ⟨11523,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11523,by decide⟩ = (⟨3955781053,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11523,by decide⟩ = (⟨2289283,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11523_0_0j0
  · exact n11523_0_0j1
  · exact n11523_0_0j2
  · exact n11523_0_0j3
  · exact n11523_0_0j4
  · exact n11523_0_0j5
  · exact n11523_0_0j6
  · exact n11523_0_0j7
  · exact n11523_0_0j8
  · exact n11523_0_0j9
  · exact n11523_0_0j10
private theorem n11524_0_0j0 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11524_0_0v (by simp) n11524_0_0t0
private theorem n11524_0_0j1 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11524_0_0v (by simp) n11524_0_0t1
private theorem n11524_0_0j2 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11524_0_0v (by simp) n11524_0_0t2
private theorem n11524_0_0j3 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11524_0_0v (by simp) n11524_0_0t3
private theorem n11524_0_0j5 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11524_0_0v (by simp) n11524_0_0t5
private theorem n11524_0_0j6 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11524_0_0v (fun _ => activeSpan139) n11524_0_0t6
private theorem n11524_0_0j7 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11524_0_0v (by simp) n11524_0_0t7
private theorem n11524_0_0j8 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11524_0_0v (by simp) n11524_0_0t8
private theorem n11524_0_0j9 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11524_0_0v (by simp) n11524_0_0t9
private theorem n11524_0_0j4 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11524_valid endpointValue11525_valid endpointPass11524_4
private theorem n11524_0_0j10 : SpanFeatureComponent (atomOwner ⟨11524,by decide⟩) 139 (⟨2289283,3276800,by decide,by decide⟩ : ℚ) (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11524_valid endpointValue11525_valid endpointPass11524_10
theorem atomReplay11524 : Numerics.SpanFeatureBounds (atomOwner ⟨11524,by decide⟩) (atomSpan ⟨11524,by decide⟩) (atomLeft ⟨11524,by decide⟩) (atomRight ⟨11524,by decide⟩) := by
  have hs : atomSpan ⟨11524,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11524,by decide⟩ = (⟨2289283,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11524,by decide⟩ = (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11524_0_0j0
  · exact n11524_0_0j1
  · exact n11524_0_0j2
  · exact n11524_0_0j3
  · exact n11524_0_0j4
  · exact n11524_0_0j5
  · exact n11524_0_0j6
  · exact n11524_0_0j7
  · exact n11524_0_0j8
  · exact n11524_0_0j9
  · exact n11524_0_0j10
private theorem n11525_0_0j0 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11525_0_0v (by simp) n11525_0_0t0
private theorem n11525_0_0j1 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11525_0_0v (by simp) n11525_0_0t1
private theorem n11525_0_0j2 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11525_0_0v (by simp) n11525_0_0t2
private theorem n11525_0_0j3 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11525_0_0v (by simp) n11525_0_0t3
private theorem n11525_0_0j5 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11525_0_0v (by simp) n11525_0_0t5
private theorem n11525_0_0j6 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11525_0_0v (fun _ => activeSpan139) n11525_0_0t6
private theorem n11525_0_0j7 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11525_0_0v (by simp) n11525_0_0t7
private theorem n11525_0_0j8 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11525_0_0v (by simp) n11525_0_0t8
private theorem n11525_0_0j9 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11525_0_0v (by simp) n11525_0_0t9
private theorem n11525_0_0j4 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11525_valid endpointValue11526_valid endpointPass11525_4
private theorem n11525_0_0j10 : SpanFeatureComponent (atomOwner ⟨11525,by decide⟩) 139 (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) (⟨98901997,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11525_valid endpointValue11526_valid endpointPass11525_10
theorem atomReplay11525 : Numerics.SpanFeatureBounds (atomOwner ⟨11525,by decide⟩) (atomSpan ⟨11525,by decide⟩) (atomLeft ⟨11525,by decide⟩) (atomRight ⟨11525,by decide⟩) := by
  have hs : atomSpan ⟨11525,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11525,by decide⟩ = (⟨791196127,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11525,by decide⟩ = (⟨98901997,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11525_0_0j0
  · exact n11525_0_0j1
  · exact n11525_0_0j2
  · exact n11525_0_0j3
  · exact n11525_0_0j4
  · exact n11525_0_0j5
  · exact n11525_0_0j6
  · exact n11525_0_0j7
  · exact n11525_0_0j8
  · exact n11525_0_0j9
  · exact n11525_0_0j10
private theorem n11526_0_0j0 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11526_0_0v (by simp) n11526_0_0t0
private theorem n11526_0_0j1 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11526_0_0v (by simp) n11526_0_0t1
private theorem n11526_0_0j2 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11526_0_0v (by simp) n11526_0_0t2
private theorem n11526_0_0j3 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11526_0_0v (by simp) n11526_0_0t3
private theorem n11526_0_0j5 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11526_0_0v (by simp) n11526_0_0t5
private theorem n11526_0_0j6 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11526_0_0v (fun _ => activeSpan139) n11526_0_0t6
private theorem n11526_0_0j7 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11526_0_0v (by simp) n11526_0_0t7
private theorem n11526_0_0j8 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11526_0_0v (by simp) n11526_0_0t8
private theorem n11526_0_0j9 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11526_0_0v (by simp) n11526_0_0t9
private theorem n11526_0_0j4 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11526_valid endpointValue11527_valid endpointPass11526_4
private theorem n11526_0_0j10 : SpanFeatureComponent (atomOwner ⟨11526,by decide⟩) 139 (⟨98901997,141557760,by decide,by decide⟩ : ℚ) (⟨146525139,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11526_valid endpointValue11527_valid endpointPass11526_10
theorem atomReplay11526 : Numerics.SpanFeatureBounds (atomOwner ⟨11526,by decide⟩) (atomSpan ⟨11526,by decide⟩) (atomLeft ⟨11526,by decide⟩) (atomRight ⟨11526,by decide⟩) := by
  have hs : atomSpan ⟨11526,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11526,by decide⟩ = (⟨98901997,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11526,by decide⟩ = (⟨146525139,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11526_0_0j0
  · exact n11526_0_0j1
  · exact n11526_0_0j2
  · exact n11526_0_0j3
  · exact n11526_0_0j4
  · exact n11526_0_0j5
  · exact n11526_0_0j6
  · exact n11526_0_0j7
  · exact n11526_0_0j8
  · exact n11526_0_0j9
  · exact n11526_0_0j10
private theorem n11527_0_0j0 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11527_0_0v (by simp) n11527_0_0t0
private theorem n11527_0_0j1 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11527_0_0v (by simp) n11527_0_0t1
private theorem n11527_0_0j2 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11527_0_0v (by simp) n11527_0_0t2
private theorem n11527_0_0j3 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11527_0_0v (by simp) n11527_0_0t3
private theorem n11527_0_0j5 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11527_0_0v (by simp) n11527_0_0t5
private theorem n11527_0_0j6 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11527_0_0v (fun _ => activeSpan139) n11527_0_0t6
private theorem n11527_0_0j7 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11527_0_0v (by simp) n11527_0_0t7
private theorem n11527_0_0j8 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11527_0_0v (by simp) n11527_0_0t8
private theorem n11527_0_0j9 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11527_0_0v (by simp) n11527_0_0t9
private theorem n11527_0_0j4 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11527_valid endpointValue11528_valid endpointPass11527_4
private theorem n11527_0_0j10 : SpanFeatureComponent (atomOwner ⟨11527,by decide⟩) 139 (⟨146525139,209715200,by decide,by decide⟩ : ℚ) (⟨3773,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11527_valid endpointValue11528_valid endpointPass11527_10
theorem atomReplay11527 : Numerics.SpanFeatureBounds (atomOwner ⟨11527,by decide⟩) (atomSpan ⟨11527,by decide⟩) (atomLeft ⟨11527,by decide⟩) (atomRight ⟨11527,by decide⟩) := by
  have hs : atomSpan ⟨11527,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11527,by decide⟩ = (⟨146525139,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11527,by decide⟩ = (⟨3773,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11527_0_0j0
  · exact n11527_0_0j1
  · exact n11527_0_0j2
  · exact n11527_0_0j3
  · exact n11527_0_0j4
  · exact n11527_0_0j5
  · exact n11527_0_0j6
  · exact n11527_0_0j7
  · exact n11527_0_0j8
  · exact n11527_0_0j9
  · exact n11527_0_0j10
private theorem n11528_0_0j0 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11528_0_0v (by simp) n11528_0_0t0
private theorem n11528_0_0j1 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11528_0_0v (by simp) n11528_0_0t1
private theorem n11528_0_0j2 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11528_0_0v (by simp) n11528_0_0t2
private theorem n11528_0_0j3 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11528_0_0v (by simp) n11528_0_0t3
private theorem n11528_0_0j5 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11528_0_0v (by simp) n11528_0_0t5
private theorem n11528_0_0j6 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11528_0_0v (fun _ => activeSpan139) n11528_0_0t6
private theorem n11528_0_0j7 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11528_0_0v (by simp) n11528_0_0t7
private theorem n11528_0_0j8 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11528_0_0v (by simp) n11528_0_0t8
private theorem n11528_0_0j9 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11528_0_0v (by simp) n11528_0_0t9
private theorem n11528_0_0j4 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11528_valid endpointValue11529_valid endpointPass11528_4
private theorem n11528_0_0j10 : SpanFeatureComponent (atomOwner ⟨11528,by decide⟩) 139 (⟨3773,5400,by decide,by decide⟩ : ℚ) (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11528_valid endpointValue11529_valid endpointPass11528_10
theorem atomReplay11528 : Numerics.SpanFeatureBounds (atomOwner ⟨11528,by decide⟩) (atomSpan ⟨11528,by decide⟩) (atomLeft ⟨11528,by decide⟩) (atomRight ⟨11528,by decide⟩) := by
  have hs : atomSpan ⟨11528,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11528,by decide⟩ = (⟨3773,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11528,by decide⟩ = (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11528_0_0j0
  · exact n11528_0_0j1
  · exact n11528_0_0j2
  · exact n11528_0_0j3
  · exact n11528_0_0j4
  · exact n11528_0_0j5
  · exact n11528_0_0j6
  · exact n11528_0_0j7
  · exact n11528_0_0j8
  · exact n11528_0_0j9
  · exact n11528_0_0j10
private theorem n11529_0_0j0 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11529_0_0v (by simp) n11529_0_0t0
private theorem n11529_0_0j1 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11529_0_0v (by simp) n11529_0_0t1
private theorem n11529_0_0j2 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11529_0_0v (by simp) n11529_0_0t2
private theorem n11529_0_0j3 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11529_0_0v (by simp) n11529_0_0t3
private theorem n11529_0_0j5 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11529_0_0v (by simp) n11529_0_0t5
private theorem n11529_0_0j6 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11529_0_0v (fun _ => activeSpan139) n11529_0_0t6
private theorem n11529_0_0j7 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11529_0_0v (by simp) n11529_0_0t7
private theorem n11529_0_0j8 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11529_0_0v (by simp) n11529_0_0t8
private theorem n11529_0_0j9 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11529_0_0v (by simp) n11529_0_0t9
private theorem n11529_0_0j4 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11529_valid endpointValue11530_valid endpointPass11529_4
private theorem n11529_0_0j10 : SpanFeatureComponent (atomOwner ⟨11529,by decide⟩) 139 (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) (⟨3663401,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11529_valid endpointValue11530_valid endpointPass11529_10
theorem atomReplay11529 : Numerics.SpanFeatureBounds (atomOwner ⟨11529,by decide⟩) (atomSpan ⟨11529,by decide⟩) (atomLeft ⟨11529,by decide⟩) (atomRight ⟨11529,by decide⟩) := by
  have hs : atomSpan ⟨11529,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11529,by decide⟩ = (⟨3956375359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11529,by decide⟩ = (⟨3663401,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11529_0_0j0
  · exact n11529_0_0j1
  · exact n11529_0_0j2
  · exact n11529_0_0j3
  · exact n11529_0_0j4
  · exact n11529_0_0j5
  · exact n11529_0_0j6
  · exact n11529_0_0j7
  · exact n11529_0_0j8
  · exact n11529_0_0j9
  · exact n11529_0_0j10
private theorem n11530_0_0j0 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11530_0_0v (by simp) n11530_0_0t0
private theorem n11530_0_0j1 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11530_0_0v (by simp) n11530_0_0t1
private theorem n11530_0_0j2 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11530_0_0v (by simp) n11530_0_0t2
private theorem n11530_0_0j3 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11530_0_0v (by simp) n11530_0_0t3
private theorem n11530_0_0j5 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11530_0_0v (by simp) n11530_0_0t5
private theorem n11530_0_0j6 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11530_0_0v (fun _ => activeSpan139) n11530_0_0t6
private theorem n11530_0_0j7 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11530_0_0v (by simp) n11530_0_0t7
private theorem n11530_0_0j8 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11530_0_0v (by simp) n11530_0_0t8
private theorem n11530_0_0j9 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11530_0_0v (by simp) n11530_0_0t9
private theorem n11530_0_0j4 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11530_valid endpointValue11531_valid endpointPass11530_4
private theorem n11530_0_0j10 : SpanFeatureComponent (atomOwner ⟨11530,by decide⟩) 139 (⟨3663401,5242880,by decide,by decide⟩ : ℚ) (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11530_valid endpointValue11531_valid endpointPass11530_10
theorem atomReplay11530 : Numerics.SpanFeatureBounds (atomOwner ⟨11530,by decide⟩) (atomSpan ⟨11530,by decide⟩) (atomLeft ⟨11530,by decide⟩) (atomRight ⟨11530,by decide⟩) := by
  have hs : atomSpan ⟨11530,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11530,by decide⟩ = (⟨3663401,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11530,by decide⟩ = (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11530_0_0j0
  · exact n11530_0_0j1
  · exact n11530_0_0j2
  · exact n11530_0_0j3
  · exact n11530_0_0j4
  · exact n11530_0_0j5
  · exact n11530_0_0j6
  · exact n11530_0_0j7
  · exact n11530_0_0j8
  · exact n11530_0_0j9
  · exact n11530_0_0j10
private theorem n11531_0_0j0 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11531_0_0v (by simp) n11531_0_0t0
private theorem n11531_0_0j1 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11531_0_0v (by simp) n11531_0_0t1
private theorem n11531_0_0j2 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11531_0_0v (by simp) n11531_0_0t2
private theorem n11531_0_0j3 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11531_0_0v (by simp) n11531_0_0t3
private theorem n11531_0_0j5 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11531_0_0v (by simp) n11531_0_0t5
private theorem n11531_0_0j6 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11531_0_0v (fun _ => activeSpan139) n11531_0_0t6
private theorem n11531_0_0j7 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11531_0_0v (by simp) n11531_0_0t7
private theorem n11531_0_0j8 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11531_0_0v (by simp) n11531_0_0t8
private theorem n11531_0_0j9 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11531_0_0v (by simp) n11531_0_0t9
private theorem n11531_0_0j4 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11531_valid endpointValue11532_valid endpointPass11531_4
private theorem n11531_0_0j10 : SpanFeatureComponent (atomOwner ⟨11531,by decide⟩) 139 (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) (⟨61822927,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11531_valid endpointValue11532_valid endpointPass11531_10
theorem atomReplay11531 : Numerics.SpanFeatureBounds (atomOwner ⟨11531,by decide⟩) (atomSpan ⟨11531,by decide⟩) (atomLeft ⟨11531,by decide⟩) (atomRight ⟨11531,by decide⟩) := by
  have hs : atomSpan ⟨11531,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11531,by decide⟩ = (⟨791314081,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11531,by decide⟩ = (⟨61822927,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11531_0_0j0
  · exact n11531_0_0j1
  · exact n11531_0_0j2
  · exact n11531_0_0j3
  · exact n11531_0_0j4
  · exact n11531_0_0j5
  · exact n11531_0_0j6
  · exact n11531_0_0j7
  · exact n11531_0_0j8
  · exact n11531_0_0j9
  · exact n11531_0_0j10
private theorem n11532_0_0j0 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11532_0_0v (by simp) n11532_0_0t0
private theorem n11532_0_0j1 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11532_0_0v (by simp) n11532_0_0t1
private theorem n11532_0_0j2 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11532_0_0v (by simp) n11532_0_0t2
private theorem n11532_0_0j3 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11532_0_0v (by simp) n11532_0_0t3
private theorem n11532_0_0j5 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11532_0_0v (by simp) n11532_0_0t5
private theorem n11532_0_0j6 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11532_0_0v (fun _ => activeSpan139) n11532_0_0t6
private theorem n11532_0_0j7 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11532_0_0v (by simp) n11532_0_0t7
private theorem n11532_0_0j8 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11532_0_0v (by simp) n11532_0_0t8
private theorem n11532_0_0j9 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11532_0_0v (by simp) n11532_0_0t9
private theorem n11532_0_0j4 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11532_valid endpointValue11533_valid endpointPass11532_4
private theorem n11532_0_0j10 : SpanFeatureComponent (atomOwner ⟨11532,by decide⟩) 139 (⟨61822927,88473600,by decide,by decide⟩ : ℚ) (⟨146546809,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11532_valid endpointValue11533_valid endpointPass11532_10
theorem atomReplay11532 : Numerics.SpanFeatureBounds (atomOwner ⟨11532,by decide⟩) (atomSpan ⟨11532,by decide⟩) (atomLeft ⟨11532,by decide⟩) (atomRight ⟨11532,by decide⟩) := by
  have hs : atomSpan ⟨11532,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11532,by decide⟩ = (⟨61822927,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11532,by decide⟩ = (⟨146546809,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11532_0_0j0
  · exact n11532_0_0j1
  · exact n11532_0_0j2
  · exact n11532_0_0j3
  · exact n11532_0_0j4
  · exact n11532_0_0j5
  · exact n11532_0_0j6
  · exact n11532_0_0j7
  · exact n11532_0_0j8
  · exact n11532_0_0j9
  · exact n11532_0_0j10
private theorem n11533_0_0j0 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11533_0_0v (by simp) n11533_0_0t0
private theorem n11533_0_0j1 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11533_0_0v (by simp) n11533_0_0t1
private theorem n11533_0_0j2 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11533_0_0v (by simp) n11533_0_0t2
private theorem n11533_0_0j3 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11533_0_0v (by simp) n11533_0_0t3
private theorem n11533_0_0j5 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11533_0_0v (by simp) n11533_0_0t5
private theorem n11533_0_0j6 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11533_0_0v (fun _ => activeSpan139) n11533_0_0t6
private theorem n11533_0_0j7 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11533_0_0v (by simp) n11533_0_0t7
private theorem n11533_0_0j8 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11533_0_0v (by simp) n11533_0_0t8
private theorem n11533_0_0j9 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11533_0_0v (by simp) n11533_0_0t9
private theorem n11533_0_0j4 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11533_valid endpointValue11534_valid endpointPass11533_4
private theorem n11533_0_0j10 : SpanFeatureComponent (atomOwner ⟨11533,by decide⟩) 139 (⟨146546809,209715200,by decide,by decide⟩ : ℚ) (⟨494607493,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11533_valid endpointValue11534_valid endpointPass11533_10
theorem atomReplay11533 : Numerics.SpanFeatureBounds (atomOwner ⟨11533,by decide⟩) (atomSpan ⟨11533,by decide⟩) (atomLeft ⟨11533,by decide⟩) (atomRight ⟨11533,by decide⟩) := by
  have hs : atomSpan ⟨11533,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11533,by decide⟩ = (⟨146546809,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11533,by decide⟩ = (⟨494607493,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11533_0_0j0
  · exact n11533_0_0j1
  · exact n11533_0_0j2
  · exact n11533_0_0j3
  · exact n11533_0_0j4
  · exact n11533_0_0j5
  · exact n11533_0_0j6
  · exact n11533_0_0j7
  · exact n11533_0_0j8
  · exact n11533_0_0j9
  · exact n11533_0_0j10
private theorem n11534_0_0j0 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11534_0_0v (by simp) n11534_0_0t0
private theorem n11534_0_0j1 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11534_0_0v (by simp) n11534_0_0t1
private theorem n11534_0_0j2 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11534_0_0v (by simp) n11534_0_0t2
private theorem n11534_0_0j3 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11534_0_0v (by simp) n11534_0_0t3
private theorem n11534_0_0j5 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11534_0_0v (by simp) n11534_0_0t5
private theorem n11534_0_0j6 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11534_0_0v (fun _ => activeSpan139) n11534_0_0t6
private theorem n11534_0_0j7 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11534_0_0v (by simp) n11534_0_0t7
private theorem n11534_0_0j8 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11534_0_0v (by simp) n11534_0_0t8
private theorem n11534_0_0j9 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11534_0_0v (by simp) n11534_0_0t9
private theorem n11534_0_0j4 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11534_valid endpointValue11535_valid endpointPass11534_4
private theorem n11534_0_0j10 : SpanFeatureComponent (atomOwner ⟨11534,by decide⟩) 139 (⟨494607493,707788800,by decide,by decide⟩ : ℚ) (⟨158278225,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11534_valid endpointValue11535_valid endpointPass11534_10
theorem atomReplay11534 : Numerics.SpanFeatureBounds (atomOwner ⟨11534,by decide⟩) (atomSpan ⟨11534,by decide⟩) (atomLeft ⟨11534,by decide⟩) (atomRight ⟨11534,by decide⟩) := by
  have hs : atomSpan ⟨11534,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11534,by decide⟩ = (⟨494607493,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11534,by decide⟩ = (⟨158278225,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11534_0_0j0
  · exact n11534_0_0j1
  · exact n11534_0_0j2
  · exact n11534_0_0j3
  · exact n11534_0_0j4
  · exact n11534_0_0j5
  · exact n11534_0_0j6
  · exact n11534_0_0j7
  · exact n11534_0_0j8
  · exact n11534_0_0j9
  · exact n11534_0_0j10
private theorem n11535_0_0j0 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11535_0_0v (by simp) n11535_0_0t0
private theorem n11535_0_0j1 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11535_0_0v (by simp) n11535_0_0t1
private theorem n11535_0_0j2 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11535_0_0v (by simp) n11535_0_0t2
private theorem n11535_0_0j3 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11535_0_0v (by simp) n11535_0_0t3
private theorem n11535_0_0j5 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11535_0_0v (by simp) n11535_0_0t5
private theorem n11535_0_0j6 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11535_0_0v (fun _ => activeSpan139) n11535_0_0t6
private theorem n11535_0_0j7 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11535_0_0v (by simp) n11535_0_0t7
private theorem n11535_0_0j8 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11535_0_0v (by simp) n11535_0_0t8
private theorem n11535_0_0j9 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11535_0_0v (by simp) n11535_0_0t9
private theorem n11535_0_0j4 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11535_valid endpointValue11536_valid endpointPass11535_4
private theorem n11535_0_0j10 : SpanFeatureComponent (atomOwner ⟨11535,by decide⟩) 139 (⟨158278225,226492416,by decide,by decide⟩ : ℚ) (⟨57249,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11535_valid endpointValue11536_valid endpointPass11535_10
theorem atomReplay11535 : Numerics.SpanFeatureBounds (atomOwner ⟨11535,by decide⟩) (atomSpan ⟨11535,by decide⟩) (atomLeft ⟨11535,by decide⟩) (atomRight ⟨11535,by decide⟩) := by
  have hs : atomSpan ⟨11535,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11535,by decide⟩ = (⟨158278225,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11535,by decide⟩ = (⟨57249,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11535_0_0j0
  · exact n11535_0_0j1
  · exact n11535_0_0j2
  · exact n11535_0_0j3
  · exact n11535_0_0j4
  · exact n11535_0_0j5
  · exact n11535_0_0j6
  · exact n11535_0_0j7
  · exact n11535_0_0j8
  · exact n11535_0_0j9
  · exact n11535_0_0j10
private theorem n11536_0_0j0 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11536_0_0v (by simp) n11536_0_0t0
private theorem n11536_0_0j1 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11536_0_0v (by simp) n11536_0_0t1
private theorem n11536_0_0j2 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11536_0_0v (by simp) n11536_0_0t2
private theorem n11536_0_0j3 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11536_0_0v (by simp) n11536_0_0t3
private theorem n11536_0_0j5 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11536_0_0v (by simp) n11536_0_0t5
private theorem n11536_0_0j6 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11536_0_0v (fun _ => activeSpan139) n11536_0_0t6
private theorem n11536_0_0j7 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11536_0_0v (by simp) n11536_0_0t7
private theorem n11536_0_0j8 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11536_0_0v (by simp) n11536_0_0t8
private theorem n11536_0_0j9 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11536_0_0v (by simp) n11536_0_0t9
private theorem n11536_0_0j4 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11536_valid endpointValue11537_valid endpointPass11536_4
private theorem n11536_0_0j10 : SpanFeatureComponent (atomOwner ⟨11536,by decide⟩) 139 (⟨57249,81920,by decide,by decide⟩ : ℚ) (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11536_valid endpointValue11537_valid endpointPass11536_10
theorem atomReplay11536 : Numerics.SpanFeatureBounds (atomOwner ⟨11536,by decide⟩) (atomSpan ⟨11536,by decide⟩) (atomLeft ⟨11536,by decide⟩) (atomRight ⟨11536,by decide⟩) := by
  have hs : atomSpan ⟨11536,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11536,by decide⟩ = (⟨57249,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11536,by decide⟩ = (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11536_0_0j0
  · exact n11536_0_0j1
  · exact n11536_0_0j2
  · exact n11536_0_0j3
  · exact n11536_0_0j4
  · exact n11536_0_0j5
  · exact n11536_0_0j6
  · exact n11536_0_0j7
  · exact n11536_0_0j8
  · exact n11536_0_0j9
  · exact n11536_0_0j10
private theorem n11537_0_0j0 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11537_0_0v (by simp) n11537_0_0t0
private theorem n11537_0_0j1 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11537_0_0v (by simp) n11537_0_0t1
private theorem n11537_0_0j2 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11537_0_0v (by simp) n11537_0_0t2
private theorem n11537_0_0j3 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11537_0_0v (by simp) n11537_0_0t3
private theorem n11537_0_0j5 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11537_0_0v (by simp) n11537_0_0t5
private theorem n11537_0_0j6 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11537_0_0v (fun _ => activeSpan139) n11537_0_0t6
private theorem n11537_0_0j7 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11537_0_0v (by simp) n11537_0_0t7
private theorem n11537_0_0j8 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11537_0_0v (by simp) n11537_0_0t8
private theorem n11537_0_0j9 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11537_0_0v (by simp) n11537_0_0t9
private theorem n11537_0_0j4 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11537_valid endpointValue11538_valid endpointPass11537_4
private theorem n11537_0_0j10 : SpanFeatureComponent (atomOwner ⟨11537,by decide⟩) 139 (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) (⟨494655011,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11537_valid endpointValue11538_valid endpointPass11537_10
theorem atomReplay11537 : Numerics.SpanFeatureBounds (atomOwner ⟨11537,by decide⟩) (atomSpan ⟨11537,by decide⟩) (atomLeft ⟨11537,by decide⟩) (atomRight ⟨11537,by decide⟩) := by
  have hs : atomSpan ⟨11537,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11537,by decide⟩ = (⟨3957145703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11537,by decide⟩ = (⟨494655011,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11537_0_0j0
  · exact n11537_0_0j1
  · exact n11537_0_0j2
  · exact n11537_0_0j3
  · exact n11537_0_0j4
  · exact n11537_0_0j5
  · exact n11537_0_0j6
  · exact n11537_0_0j7
  · exact n11537_0_0j8
  · exact n11537_0_0j9
  · exact n11537_0_0j10
private theorem n11538_0_0j0 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11538_0_0v (by simp) n11538_0_0t0
private theorem n11538_0_0j1 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11538_0_0v (by simp) n11538_0_0t1
private theorem n11538_0_0j2 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11538_0_0v (by simp) n11538_0_0t2
private theorem n11538_0_0j3 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11538_0_0v (by simp) n11538_0_0t3
private theorem n11538_0_0j5 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11538_0_0v (by simp) n11538_0_0t5
private theorem n11538_0_0j6 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11538_0_0v (fun _ => activeSpan139) n11538_0_0t6
private theorem n11538_0_0j7 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11538_0_0v (by simp) n11538_0_0t7
private theorem n11538_0_0j8 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11538_0_0v (by simp) n11538_0_0t8
private theorem n11538_0_0j9 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11538_0_0v (by simp) n11538_0_0t9
private theorem n11538_0_0j4 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11538_valid endpointValue11539_valid endpointPass11538_4
private theorem n11538_0_0j10 : SpanFeatureComponent (atomOwner ⟨11538,by decide⟩) 139 (⟨494655011,707788800,by decide,by decide⟩ : ℚ) (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11538_valid endpointValue11539_valid endpointPass11538_10
theorem atomReplay11538 : Numerics.SpanFeatureBounds (atomOwner ⟨11538,by decide⟩) (atomSpan ⟨11538,by decide⟩) (atomLeft ⟨11538,by decide⟩) (atomRight ⟨11538,by decide⟩) := by
  have hs : atomSpan ⟨11538,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11538,by decide⟩ = (⟨494655011,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11538,by decide⟩ = (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11538_0_0j0
  · exact n11538_0_0j1
  · exact n11538_0_0j2
  · exact n11538_0_0j3
  · exact n11538_0_0j4
  · exact n11538_0_0j5
  · exact n11538_0_0j6
  · exact n11538_0_0j7
  · exact n11538_0_0j8
  · exact n11538_0_0j9
  · exact n11538_0_0j10
private theorem n11539_0_0j0 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11539_0_0v (by simp) n11539_0_0t0
private theorem n11539_0_0j1 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11539_0_0v (by simp) n11539_0_0t1
private theorem n11539_0_0j2 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11539_0_0v (by simp) n11539_0_0t2
private theorem n11539_0_0j3 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11539_0_0v (by simp) n11539_0_0t3
private theorem n11539_0_0j5 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11539_0_0v (by simp) n11539_0_0t5
private theorem n11539_0_0j6 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11539_0_0v (fun _ => activeSpan139) n11539_0_0t6
private theorem n11539_0_0j7 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11539_0_0v (by simp) n11539_0_0t7
private theorem n11539_0_0j8 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11539_0_0v (by simp) n11539_0_0t8
private theorem n11539_0_0j9 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11539_0_0v (by simp) n11539_0_0t9
private theorem n11539_0_0j4 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11539_valid endpointValue11540_valid endpointPass11539_4
private theorem n11539_0_0j10 : SpanFeatureComponent (atomOwner ⟨11539,by decide⟩) 139 (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) (⟨146567927,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11539_valid endpointValue11540_valid endpointPass11539_10
theorem atomReplay11539 : Numerics.SpanFeatureBounds (atomOwner ⟨11539,by decide⟩) (atomSpan ⟨11539,by decide⟩) (atomLeft ⟨11539,by decide⟩) (atomRight ⟨11539,by decide⟩) := by
  have hs : atomSpan ⟨11539,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11539,by decide⟩ = (⟨6331659383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11539,by decide⟩ = (⟨146567927,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11539_0_0j0
  · exact n11539_0_0j1
  · exact n11539_0_0j2
  · exact n11539_0_0j3
  · exact n11539_0_0j4
  · exact n11539_0_0j5
  · exact n11539_0_0j6
  · exact n11539_0_0j7
  · exact n11539_0_0j8
  · exact n11539_0_0j9
  · exact n11539_0_0j10
private theorem n11540_0_0j0 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11540_0_0v (by simp) n11540_0_0t0
private theorem n11540_0_0j1 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11540_0_0v (by simp) n11540_0_0t1
private theorem n11540_0_0j2 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11540_0_0v (by simp) n11540_0_0t2
private theorem n11540_0_0j3 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11540_0_0v (by simp) n11540_0_0t3
private theorem n11540_0_0j5 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11540_0_0v (by simp) n11540_0_0t5
private theorem n11540_0_0j6 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11540_0_0v (fun _ => activeSpan139) n11540_0_0t6
private theorem n11540_0_0j7 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11540_0_0v (by simp) n11540_0_0t7
private theorem n11540_0_0j8 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11540_0_0v (by simp) n11540_0_0t8
private theorem n11540_0_0j9 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11540_0_0v (by simp) n11540_0_0t9
private theorem n11540_0_0j4 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11540_valid endpointValue11541_valid endpointPass11540_4
private theorem n11540_0_0j10 : SpanFeatureComponent (atomOwner ⟨11540,by decide⟩) 139 (⟨146567927,209715200,by decide,by decide⟩ : ℚ) (⟨12366961,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11540_valid endpointValue11541_valid endpointPass11540_10
theorem atomReplay11540 : Numerics.SpanFeatureBounds (atomOwner ⟨11540,by decide⟩) (atomSpan ⟨11540,by decide⟩) (atomLeft ⟨11540,by decide⟩) (atomRight ⟨11540,by decide⟩) := by
  have hs : atomSpan ⟨11540,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11540,by decide⟩ = (⟨146567927,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11540,by decide⟩ = (⟨12366961,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11540_0_0j0
  · exact n11540_0_0j1
  · exact n11540_0_0j2
  · exact n11540_0_0j3
  · exact n11540_0_0j4
  · exact n11540_0_0j5
  · exact n11540_0_0j6
  · exact n11540_0_0j7
  · exact n11540_0_0j8
  · exact n11540_0_0j9
  · exact n11540_0_0j10
private theorem n11541_0_0j0 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11541_0_0v (by simp) n11541_0_0t0
private theorem n11541_0_0j1 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11541_0_0v (by simp) n11541_0_0t1
private theorem n11541_0_0j2 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11541_0_0v (by simp) n11541_0_0t2
private theorem n11541_0_0j3 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11541_0_0v (by simp) n11541_0_0t3
private theorem n11541_0_0j5 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11541_0_0v (by simp) n11541_0_0t5
private theorem n11541_0_0j6 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11541_0_0v (fun _ => activeSpan139) n11541_0_0t6
private theorem n11541_0_0j7 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11541_0_0v (by simp) n11541_0_0t7
private theorem n11541_0_0j8 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11541_0_0v (by simp) n11541_0_0t8
private theorem n11541_0_0j9 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11541_0_0v (by simp) n11541_0_0t9
private theorem n11541_0_0j4 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11541_valid endpointValue11542_valid endpointPass11541_4
private theorem n11541_0_0j10 : SpanFeatureComponent (atomOwner ⟨11541,by decide⟩) 139 (⟨12366961,17694720,by decide,by decide⟩ : ℚ) (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11541_valid endpointValue11542_valid endpointPass11541_10
theorem atomReplay11541 : Numerics.SpanFeatureBounds (atomOwner ⟨11541,by decide⟩) (atomSpan ⟨11541,by decide⟩) (atomLeft ⟨11541,by decide⟩) (atomRight ⟨11541,by decide⟩) := by
  have hs : atomSpan ⟨11541,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11541,by decide⟩ = (⟨12366961,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11541,by decide⟩ = (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11541_0_0j0
  · exact n11541_0_0j1
  · exact n11541_0_0j2
  · exact n11541_0_0j3
  · exact n11541_0_0j4
  · exact n11541_0_0j5
  · exact n11541_0_0j6
  · exact n11541_0_0j7
  · exact n11541_0_0j8
  · exact n11541_0_0j9
  · exact n11541_0_0j10
private theorem n11542_0_0j0 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11542_0_0v (by simp) n11542_0_0t0
private theorem n11542_0_0j1 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11542_0_0v (by simp) n11542_0_0t1
private theorem n11542_0_0j2 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11542_0_0v (by simp) n11542_0_0t2
private theorem n11542_0_0j3 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11542_0_0v (by simp) n11542_0_0t3
private theorem n11542_0_0j5 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11542_0_0v (by simp) n11542_0_0t5
private theorem n11542_0_0j6 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11542_0_0v (fun _ => activeSpan139) n11542_0_0t6
private theorem n11542_0_0j7 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11542_0_0v (by simp) n11542_0_0t7
private theorem n11542_0_0j8 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11542_0_0v (by simp) n11542_0_0t8
private theorem n11542_0_0j9 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11542_0_0v (by simp) n11542_0_0t9
private theorem n11542_0_0j4 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11542_valid endpointValue11543_valid endpointPass11542_4
private theorem n11542_0_0j10 : SpanFeatureComponent (atomOwner ⟨11542,by decide⟩) 139 (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) (⟨18322283,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11542_valid endpointValue11543_valid endpointPass11542_10
theorem atomReplay11542 : Numerics.SpanFeatureBounds (atomOwner ⟨11542,by decide⟩) (atomSpan ⟨11542,by decide⟩) (atomLeft ⟨11542,by decide⟩) (atomRight ⟨11542,by decide⟩) := by
  have hs : atomSpan ⟨11542,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11542,by decide⟩ = (⟨791504111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11542,by decide⟩ = (⟨18322283,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11542_0_0j0
  · exact n11542_0_0j1
  · exact n11542_0_0j2
  · exact n11542_0_0j3
  · exact n11542_0_0j4
  · exact n11542_0_0j5
  · exact n11542_0_0j6
  · exact n11542_0_0j7
  · exact n11542_0_0j8
  · exact n11542_0_0j9
  · exact n11542_0_0j10
private theorem n11543_0_0j0 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11543_0_0v (by simp) n11543_0_0t0
private theorem n11543_0_0j1 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11543_0_0v (by simp) n11543_0_0t1
private theorem n11543_0_0j2 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11543_0_0v (by simp) n11543_0_0t2
private theorem n11543_0_0j3 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11543_0_0v (by simp) n11543_0_0t3
private theorem n11543_0_0j5 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11543_0_0v (by simp) n11543_0_0t5
private theorem n11543_0_0j6 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11543_0_0v (fun _ => activeSpan139) n11543_0_0t6
private theorem n11543_0_0j7 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11543_0_0v (by simp) n11543_0_0t7
private theorem n11543_0_0j8 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11543_0_0v (by simp) n11543_0_0t8
private theorem n11543_0_0j9 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11543_0_0v (by simp) n11543_0_0t9
private theorem n11543_0_0j4 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11543_valid endpointValue11544_valid endpointPass11543_4
private theorem n11543_0_0j10 : SpanFeatureComponent (atomOwner ⟨11543,by decide⟩) 139 (⟨18322283,26214400,by decide,by decide⟩ : ℚ) (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11543_valid endpointValue11544_valid endpointPass11543_10
theorem atomReplay11543 : Numerics.SpanFeatureBounds (atomOwner ⟨11543,by decide⟩) (atomSpan ⟨11543,by decide⟩) (atomLeft ⟨11543,by decide⟩) (atomRight ⟨11543,by decide⟩) := by
  have hs : atomSpan ⟨11543,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11543,by decide⟩ = (⟨18322283,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11543,by decide⟩ = (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11543_0_0j0
  · exact n11543_0_0j1
  · exact n11543_0_0j2
  · exact n11543_0_0j3
  · exact n11543_0_0j4
  · exact n11543_0_0j5
  · exact n11543_0_0j6
  · exact n11543_0_0j7
  · exact n11543_0_0j8
  · exact n11543_0_0j9
  · exact n11543_0_0j10
private theorem n11544_0_0j0 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11544_0_0v (by simp) n11544_0_0t0
private theorem n11544_0_0j1 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11544_0_0v (by simp) n11544_0_0t1
private theorem n11544_0_0j2 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11544_0_0v (by simp) n11544_0_0t2
private theorem n11544_0_0j3 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11544_0_0v (by simp) n11544_0_0t3
private theorem n11544_0_0j5 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11544_0_0v (by simp) n11544_0_0t5
private theorem n11544_0_0j6 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11544_0_0v (fun _ => activeSpan139) n11544_0_0t6
private theorem n11544_0_0j7 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11544_0_0v (by simp) n11544_0_0t7
private theorem n11544_0_0j8 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11544_0_0v (by simp) n11544_0_0t8
private theorem n11544_0_0j9 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11544_0_0v (by simp) n11544_0_0t9
private theorem n11544_0_0j4 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11544_valid endpointValue11545_valid endpointPass11544_4
private theorem n11544_0_0j10 : SpanFeatureComponent (atomOwner ⟨11544,by decide⟩) 139 (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) (⟨234533399,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11544_valid endpointValue11545_valid endpointPass11544_10
theorem atomReplay11544 : Numerics.SpanFeatureBounds (atomOwner ⟨11544,by decide⟩) (atomSpan ⟨11544,by decide⟩) (atomLeft ⟨11544,by decide⟩) (atomRight ⟨11544,by decide⟩) := by
  have hs : atomSpan ⟨11544,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11544,by decide⟩ = (⟨3957705233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11544,by decide⟩ = (⟨234533399,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11544_0_0j0
  · exact n11544_0_0j1
  · exact n11544_0_0j2
  · exact n11544_0_0j3
  · exact n11544_0_0j4
  · exact n11544_0_0j5
  · exact n11544_0_0j6
  · exact n11544_0_0j7
  · exact n11544_0_0j8
  · exact n11544_0_0j9
  · exact n11544_0_0j10
private theorem n11545_0_0j0 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11545_0_0v (by simp) n11545_0_0t0
private theorem n11545_0_0j1 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11545_0_0v (by simp) n11545_0_0t1
private theorem n11545_0_0j2 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11545_0_0v (by simp) n11545_0_0t2
private theorem n11545_0_0j3 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11545_0_0v (by simp) n11545_0_0t3
private theorem n11545_0_0j5 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11545_0_0v (by simp) n11545_0_0t5
private theorem n11545_0_0j6 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11545_0_0v (fun _ => activeSpan139) n11545_0_0t6
private theorem n11545_0_0j7 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11545_0_0v (by simp) n11545_0_0t7
private theorem n11545_0_0j8 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11545_0_0v (by simp) n11545_0_0t8
private theorem n11545_0_0j9 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11545_0_0v (by simp) n11545_0_0t9
private theorem n11545_0_0j4 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11545_valid endpointValue11546_valid endpointPass11545_4
private theorem n11545_0_0j10 : SpanFeatureComponent (atomOwner ⟨11545,by decide⟩) 139 (⟨234533399,335544320,by decide,by decide⟩ : ℚ) (⟨966259,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11545_valid endpointValue11546_valid endpointPass11545_10
theorem atomReplay11545 : Numerics.SpanFeatureBounds (atomOwner ⟨11545,by decide⟩) (atomSpan ⟨11545,by decide⟩) (atomLeft ⟨11545,by decide⟩) (atomRight ⟨11545,by decide⟩) := by
  have hs : atomSpan ⟨11545,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11545,by decide⟩ = (⟨234533399,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11545,by decide⟩ = (⟨966259,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11545_0_0j0
  · exact n11545_0_0j1
  · exact n11545_0_0j2
  · exact n11545_0_0j3
  · exact n11545_0_0j4
  · exact n11545_0_0j5
  · exact n11545_0_0j6
  · exact n11545_0_0j7
  · exact n11545_0_0j8
  · exact n11545_0_0j9
  · exact n11545_0_0j10
private theorem n11546_0_0j0 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11546_0_0v (by simp) n11546_0_0t0
private theorem n11546_0_0j1 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11546_0_0v (by simp) n11546_0_0t1
private theorem n11546_0_0j2 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11546_0_0v (by simp) n11546_0_0t2
private theorem n11546_0_0j3 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11546_0_0v (by simp) n11546_0_0t3
private theorem n11546_0_0j5 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11546_0_0v (by simp) n11546_0_0t5
private theorem n11546_0_0j6 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11546_0_0v (fun _ => activeSpan139) n11546_0_0t6
private theorem n11546_0_0j7 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11546_0_0v (by simp) n11546_0_0t7
private theorem n11546_0_0j8 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11546_0_0v (by simp) n11546_0_0t8
private theorem n11546_0_0j9 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11546_0_0v (by simp) n11546_0_0t9
private theorem n11546_0_0j4 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11546_valid endpointValue11547_valid endpointPass11546_4
private theorem n11546_0_0j10 : SpanFeatureComponent (atomOwner ⟨11546,by decide⟩) 139 (⟨966259,1382400,by decide,by decide⟩ : ℚ) (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11546_valid endpointValue11547_valid endpointPass11546_10
theorem atomReplay11546 : Numerics.SpanFeatureBounds (atomOwner ⟨11546,by decide⟩) (atomSpan ⟨11546,by decide⟩) (atomLeft ⟨11546,by decide⟩) (atomRight ⟨11546,by decide⟩) := by
  have hs : atomSpan ⟨11546,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11546,by decide⟩ = (⟨966259,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11546,by decide⟩ = (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11546_0_0j0
  · exact n11546_0_0j1
  · exact n11546_0_0j2
  · exact n11546_0_0j3
  · exact n11546_0_0j4
  · exact n11546_0_0j5
  · exact n11546_0_0j6
  · exact n11546_0_0j7
  · exact n11546_0_0j8
  · exact n11546_0_0j9
  · exact n11546_0_0j10
private theorem n11547_0_0j0 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11547_0_0v (by simp) n11547_0_0t0
private theorem n11547_0_0j1 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11547_0_0v (by simp) n11547_0_0t1
private theorem n11547_0_0j2 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11547_0_0v (by simp) n11547_0_0t2
private theorem n11547_0_0j3 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11547_0_0v (by simp) n11547_0_0t3
private theorem n11547_0_0j5 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11547_0_0v (by simp) n11547_0_0t5
private theorem n11547_0_0j6 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11547_0_0v (fun _ => activeSpan139) n11547_0_0t6
private theorem n11547_0_0j7 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11547_0_0v (by simp) n11547_0_0t7
private theorem n11547_0_0j8 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11547_0_0v (by simp) n11547_0_0t8
private theorem n11547_0_0j9 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11547_0_0v (by simp) n11547_0_0t9
private theorem n11547_0_0j4 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11547_valid endpointValue11548_valid endpointPass11547_4
private theorem n11547_0_0j10 : SpanFeatureComponent (atomOwner ⟨11547,by decide⟩) 139 (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) (⟨29317689,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11547_valid endpointValue11548_valid endpointPass11547_10
theorem atomReplay11547 : Numerics.SpanFeatureBounds (atomOwner ⟨11547,by decide⟩) (atomSpan ⟨11547,by decide⟩) (atomLeft ⟨11547,by decide⟩) (atomRight ⟨11547,by decide⟩) := by
  have hs : atomSpan ⟨11547,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11547,by decide⟩ = (⟨31662739999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11547,by decide⟩ = (⟨29317689,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11547_0_0j0
  · exact n11547_0_0j1
  · exact n11547_0_0j2
  · exact n11547_0_0j3
  · exact n11547_0_0j4
  · exact n11547_0_0j5
  · exact n11547_0_0j6
  · exact n11547_0_0j7
  · exact n11547_0_0j8
  · exact n11547_0_0j9
  · exact n11547_0_0j10
private theorem n11548_0_0j0 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11548_0_0v (by simp) n11548_0_0t0
private theorem n11548_0_0j1 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11548_0_0v (by simp) n11548_0_0t1
private theorem n11548_0_0j2 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11548_0_0v (by simp) n11548_0_0t2
private theorem n11548_0_0j3 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11548_0_0v (by simp) n11548_0_0t3
private theorem n11548_0_0j5 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11548_0_0v (by simp) n11548_0_0t5
private theorem n11548_0_0j6 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11548_0_0v (fun _ => activeSpan139) n11548_0_0t6
private theorem n11548_0_0j7 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11548_0_0v (by simp) n11548_0_0t7
private theorem n11548_0_0j8 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11548_0_0v (by simp) n11548_0_0t8
private theorem n11548_0_0j9 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11548_0_0v (by simp) n11548_0_0t9
private theorem n11548_0_0j4 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11548_valid endpointValue11549_valid endpointPass11548_4
private theorem n11548_0_0j10 : SpanFeatureComponent (atomOwner ⟨11548,by decide⟩) 139 (⟨29317689,41943040,by decide,by decide⟩ : ℚ) (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11548_valid endpointValue11549_valid endpointPass11548_10
theorem atomReplay11548 : Numerics.SpanFeatureBounds (atomOwner ⟨11548,by decide⟩) (atomSpan ⟨11548,by decide⟩) (atomLeft ⟨11548,by decide⟩) (atomRight ⟨11548,by decide⟩) := by
  have hs : atomSpan ⟨11548,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11548,by decide⟩ = (⟨29317689,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11548,by decide⟩ = (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11548_0_0j0
  · exact n11548_0_0j1
  · exact n11548_0_0j2
  · exact n11548_0_0j3
  · exact n11548_0_0j4
  · exact n11548_0_0j5
  · exact n11548_0_0j6
  · exact n11548_0_0j7
  · exact n11548_0_0j8
  · exact n11548_0_0j9
  · exact n11548_0_0j10
private theorem n11549_0_0j0 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11549_0_0v (by simp) n11549_0_0t0
private theorem n11549_0_0j1 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11549_0_0v (by simp) n11549_0_0t1
private theorem n11549_0_0j2 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11549_0_0v (by simp) n11549_0_0t2
private theorem n11549_0_0j3 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11549_0_0v (by simp) n11549_0_0t3
private theorem n11549_0_0j5 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11549_0_0v (by simp) n11549_0_0t5
private theorem n11549_0_0j6 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11549_0_0v (fun _ => activeSpan139) n11549_0_0t6
private theorem n11549_0_0j7 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11549_0_0v (by simp) n11549_0_0t7
private theorem n11549_0_0j8 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11549_0_0v (by simp) n11549_0_0t8
private theorem n11549_0_0j9 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11549_0_0v (by simp) n11549_0_0t9
private theorem n11549_0_0j4 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11549_valid endpointValue11550_valid endpointPass11549_4
private theorem n11549_0_0j10 : SpanFeatureComponent (atomOwner ⟨11549,by decide⟩) 139 (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) (⟨98949467,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11549_valid endpointValue11550_valid endpointPass11549_10
theorem atomReplay11549 : Numerics.SpanFeatureBounds (atomOwner ⟨11549,by decide⟩) (atomSpan ⟨11549,by decide⟩) (atomLeft ⟨11549,by decide⟩) (atomRight ⟨11549,by decide⟩) := by
  have hs : atomSpan ⟨11549,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11549,by decide⟩ = (⟨31663467269,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11549,by decide⟩ = (⟨98949467,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11549_0_0j0
  · exact n11549_0_0j1
  · exact n11549_0_0j2
  · exact n11549_0_0j3
  · exact n11549_0_0j4
  · exact n11549_0_0j5
  · exact n11549_0_0j6
  · exact n11549_0_0j7
  · exact n11549_0_0j8
  · exact n11549_0_0j9
  · exact n11549_0_0j10
private theorem n11550_0_0j0 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11550_0_0v (by simp) n11550_0_0t0
private theorem n11550_0_0j1 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11550_0_0v (by simp) n11550_0_0t1
private theorem n11550_0_0j2 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11550_0_0v (by simp) n11550_0_0t2
private theorem n11550_0_0j3 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11550_0_0v (by simp) n11550_0_0t3
private theorem n11550_0_0j5 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11550_0_0v (by simp) n11550_0_0t5
private theorem n11550_0_0j6 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11550_0_0v (fun _ => activeSpan139) n11550_0_0t6
private theorem n11550_0_0j7 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11550_0_0v (by simp) n11550_0_0t7
private theorem n11550_0_0j8 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11550_0_0v (by simp) n11550_0_0t8
private theorem n11550_0_0j9 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11550_0_0v (by simp) n11550_0_0t9
private theorem n11550_0_0j4 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11550_valid endpointValue11551_valid endpointPass11550_4
private theorem n11550_0_0j10 : SpanFeatureComponent (atomOwner ⟨11550,by decide⟩) 139 (⟨98949467,141557760,by decide,by decide⟩ : ℚ) (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11550_valid endpointValue11551_valid endpointPass11550_10
theorem atomReplay11550 : Numerics.SpanFeatureBounds (atomOwner ⟨11550,by decide⟩) (atomSpan ⟨11550,by decide⟩) (atomLeft ⟨11550,by decide⟩) (atomRight ⟨11550,by decide⟩) := by
  have hs : atomSpan ⟨11550,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11550,by decide⟩ = (⟨98949467,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11550,by decide⟩ = (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11550_0_0j0
  · exact n11550_0_0j1
  · exact n11550_0_0j2
  · exact n11550_0_0j3
  · exact n11550_0_0j4
  · exact n11550_0_0j5
  · exact n11550_0_0j6
  · exact n11550_0_0j7
  · exact n11550_0_0j8
  · exact n11550_0_0j9
  · exact n11550_0_0j10
private theorem n11551_0_0j0 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11551_0_0v (by simp) n11551_0_0t0
private theorem n11551_0_0j1 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11551_0_0v (by simp) n11551_0_0t1
private theorem n11551_0_0j2 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11551_0_0v (by simp) n11551_0_0t2
private theorem n11551_0_0j3 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11551_0_0v (by simp) n11551_0_0t3
private theorem n11551_0_0j5 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11551_0_0v (by simp) n11551_0_0t5
private theorem n11551_0_0j6 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11551_0_0v (fun _ => activeSpan139) n11551_0_0t6
private theorem n11551_0_0j7 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11551_0_0v (by simp) n11551_0_0t7
private theorem n11551_0_0j8 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11551_0_0v (by simp) n11551_0_0t8
private theorem n11551_0_0j9 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11551_0_0v (by simp) n11551_0_0t9
private theorem n11551_0_0j4 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11551_valid endpointValue11552_valid endpointPass11551_4
private theorem n11551_0_0j10 : SpanFeatureComponent (atomOwner ⟨11551,by decide⟩) 139 (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11551_valid endpointValue11552_valid endpointPass11551_10
theorem atomReplay11551 : Numerics.SpanFeatureBounds (atomOwner ⟨11551,by decide⟩) (atomSpan ⟨11551,by decide⟩) (atomLeft ⟨11551,by decide⟩) (atomRight ⟨11551,by decide⟩) := by
  have hs : atomSpan ⟨11551,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11551,by decide⟩ = (⟨1172747801,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11551,by decide⟩ = (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11551_0_0j0
  · exact n11551_0_0j1
  · exact n11551_0_0j2
  · exact n11551_0_0j3
  · exact n11551_0_0j4
  · exact n11551_0_0j5
  · exact n11551_0_0j6
  · exact n11551_0_0j7
  · exact n11551_0_0j8
  · exact n11551_0_0j9
  · exact n11551_0_0j10

theorem replayPart360 : CoversIndices AtomReplayed 11520 11552 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11520 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11520
  · intro h
    exact atomReplay11521
  · intro h
    exact atomReplay11522
  · intro h
    exact atomReplay11523
  · intro h
    exact atomReplay11524
  · intro h
    exact atomReplay11525
  · intro h
    exact atomReplay11526
  · intro h
    exact atomReplay11527
  · intro h
    exact atomReplay11528
  · intro h
    exact atomReplay11529
  · intro h
    exact atomReplay11530
  · intro h
    exact atomReplay11531
  · intro h
    exact atomReplay11532
  · intro h
    exact atomReplay11533
  · intro h
    exact atomReplay11534
  · intro h
    exact atomReplay11535
  · intro h
    exact atomReplay11536
  · intro h
    exact atomReplay11537
  · intro h
    exact atomReplay11538
  · intro h
    exact atomReplay11539
  · intro h
    exact atomReplay11540
  · intro h
    exact atomReplay11541
  · intro h
    exact atomReplay11542
  · intro h
    exact atomReplay11543
  · intro h
    exact atomReplay11544
  · intro h
    exact atomReplay11545
  · intro h
    exact atomReplay11546
  · intro h
    exact atomReplay11547
  · intro h
    exact atomReplay11548
  · intro h
    exact atomReplay11549
  · intro h
    exact atomReplay11550
  · intro h
    exact atomReplay11551
end Frankl.CertificateFeature
