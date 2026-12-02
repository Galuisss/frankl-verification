import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part361
import Frankl.CertificateFeatureReplay.Part359
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11552_0_0j0 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11552_0_0v (by simp) n11552_0_0t0
private theorem n11552_0_0j1 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11552_0_0v (by simp) n11552_0_0t1
private theorem n11552_0_0j2 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11552_0_0v (by simp) n11552_0_0t2
private theorem n11552_0_0j3 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11552_0_0v (by simp) n11552_0_0t3
private theorem n11552_0_0j5 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11552_0_0v (by simp) n11552_0_0t5
private theorem n11552_0_0j6 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11552_0_0v (fun _ => activeSpan139) n11552_0_0t6
private theorem n11552_0_0j7 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11552_0_0v (by simp) n11552_0_0t7
private theorem n11552_0_0j8 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11552_0_0v (by simp) n11552_0_0t8
private theorem n11552_0_0j9 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11552_0_0v (by simp) n11552_0_0t9
private theorem n11552_0_0j4 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11552_valid endpointValue11553_valid endpointPass11552_4
private theorem n11552_0_0j10 : SpanFeatureComponent (atomOwner ⟨11552,by decide⟩) 139 (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) (⟨2290601,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11552_valid endpointValue11553_valid endpointPass11552_10
theorem atomReplay11552 : Numerics.SpanFeatureBounds (atomOwner ⟨11552,by decide⟩) (atomSpan ⟨11552,by decide⟩) (atomLeft ⟨11552,by decide⟩) (atomRight ⟨11552,by decide⟩) := by
  have hs : atomSpan ⟨11552,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11552,by decide⟩ = (⟨3958068853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11552,by decide⟩ = (⟨2290601,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11552_0_0j0
  · exact n11552_0_0j1
  · exact n11552_0_0j2
  · exact n11552_0_0j3
  · exact n11552_0_0j4
  · exact n11552_0_0j5
  · exact n11552_0_0j6
  · exact n11552_0_0j7
  · exact n11552_0_0j8
  · exact n11552_0_0j9
  · exact n11552_0_0j10
private theorem n11553_0_0j0 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11553_0_0v (by simp) n11553_0_0t0
private theorem n11553_0_0j1 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11553_0_0v (by simp) n11553_0_0t1
private theorem n11553_0_0j2 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11553_0_0v (by simp) n11553_0_0t2
private theorem n11553_0_0j3 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11553_0_0v (by simp) n11553_0_0t3
private theorem n11553_0_0j5 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11553_0_0v (by simp) n11553_0_0t5
private theorem n11553_0_0j6 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11553_0_0v (fun _ => activeSpan139) n11553_0_0t6
private theorem n11553_0_0j7 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11553_0_0v (by simp) n11553_0_0t7
private theorem n11553_0_0j8 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11553_0_0v (by simp) n11553_0_0t8
private theorem n11553_0_0j9 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11553_0_0v (by simp) n11553_0_0t9
private theorem n11553_0_0j4 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11553_valid endpointValue11554_valid endpointPass11553_4
private theorem n11553_0_0j10 : SpanFeatureComponent (atomOwner ⟨11553,by decide⟩) 139 (⟨2290601,3276800,by decide,by decide⟩ : ℚ) (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11553_valid endpointValue11554_valid endpointPass11553_10
theorem atomReplay11553 : Numerics.SpanFeatureBounds (atomOwner ⟨11553,by decide⟩) (atomSpan ⟨11553,by decide⟩) (atomLeft ⟨11553,by decide⟩) (atomRight ⟨11553,by decide⟩) := by
  have hs : atomSpan ⟨11553,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11553,by decide⟩ = (⟨2290601,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11553,by decide⟩ = (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11553_0_0j0
  · exact n11553_0_0j1
  · exact n11553_0_0j2
  · exact n11553_0_0j3
  · exact n11553_0_0j4
  · exact n11553_0_0j5
  · exact n11553_0_0j6
  · exact n11553_0_0j7
  · exact n11553_0_0j8
  · exact n11553_0_0j9
  · exact n11553_0_0j10
private theorem n11554_0_0j0 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11554_0_0v (by simp) n11554_0_0t0
private theorem n11554_0_0j1 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11554_0_0v (by simp) n11554_0_0t1
private theorem n11554_0_0j2 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11554_0_0v (by simp) n11554_0_0t2
private theorem n11554_0_0j3 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11554_0_0v (by simp) n11554_0_0t3
private theorem n11554_0_0j5 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11554_0_0v (by simp) n11554_0_0t5
private theorem n11554_0_0j6 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11554_0_0v (fun _ => activeSpan139) n11554_0_0t6
private theorem n11554_0_0j7 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11554_0_0v (by simp) n11554_0_0t7
private theorem n11554_0_0j8 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11554_0_0v (by simp) n11554_0_0t8
private theorem n11554_0_0j9 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11554_0_0v (by simp) n11554_0_0t9
private theorem n11554_0_0j4 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11554_valid endpointValue11555_valid endpointPass11554_4
private theorem n11554_0_0j10 : SpanFeatureComponent (atomOwner ⟨11554,by decide⟩) 139 (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11554_valid endpointValue11555_valid endpointPass11554_10
theorem atomReplay11554 : Numerics.SpanFeatureBounds (atomOwner ⟨11554,by decide⟩) (atomSpan ⟨11554,by decide⟩) (atomLeft ⟨11554,by decide⟩) (atomRight ⟨11554,by decide⟩) := by
  have hs : atomSpan ⟨11554,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11554,by decide⟩ = (⟨3958247699,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11554,by decide⟩ = (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11554_0_0j0
  · exact n11554_0_0j1
  · exact n11554_0_0j2
  · exact n11554_0_0j3
  · exact n11554_0_0j4
  · exact n11554_0_0j5
  · exact n11554_0_0j6
  · exact n11554_0_0j7
  · exact n11554_0_0j8
  · exact n11554_0_0j9
  · exact n11554_0_0j10
private theorem n11555_0_0j0 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11555_0_0v (by simp) n11555_0_0t0
private theorem n11555_0_0j1 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11555_0_0v (by simp) n11555_0_0t1
private theorem n11555_0_0j2 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11555_0_0v (by simp) n11555_0_0t2
private theorem n11555_0_0j3 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11555_0_0v (by simp) n11555_0_0t3
private theorem n11555_0_0j5 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11555_0_0v (by simp) n11555_0_0t5
private theorem n11555_0_0j6 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11555_0_0v (fun _ => activeSpan139) n11555_0_0t6
private theorem n11555_0_0j7 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11555_0_0v (by simp) n11555_0_0t7
private theorem n11555_0_0j8 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11555_0_0v (by simp) n11555_0_0t8
private theorem n11555_0_0j9 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11555_0_0v (by simp) n11555_0_0t9
private theorem n11555_0_0j4 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11555_valid endpointValue11556_valid endpointPass11555_4
private theorem n11555_0_0j10 : SpanFeatureComponent (atomOwner ⟨11555,by decide⟩) 139 (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) (⟨98958409,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11555_valid endpointValue11556_valid endpointPass11555_10
theorem atomReplay11555 : Numerics.SpanFeatureBounds (atomOwner ⟨11555,by decide⟩) (atomSpan ⟨11555,by decide⟩) (atomLeft ⟨11555,by decide⟩) (atomRight ⟨11555,by decide⟩) := by
  have hs : atomSpan ⟨11555,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11555,by decide⟩ = (⟨1172827287,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11555,by decide⟩ = (⟨98958409,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11555_0_0j0
  · exact n11555_0_0j1
  · exact n11555_0_0j2
  · exact n11555_0_0j3
  · exact n11555_0_0j4
  · exact n11555_0_0j5
  · exact n11555_0_0j6
  · exact n11555_0_0j7
  · exact n11555_0_0j8
  · exact n11555_0_0j9
  · exact n11555_0_0j10
private theorem n11556_0_0j0 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11556_0_0v (by simp) n11556_0_0t0
private theorem n11556_0_0j1 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11556_0_0v (by simp) n11556_0_0t1
private theorem n11556_0_0j2 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11556_0_0v (by simp) n11556_0_0t2
private theorem n11556_0_0j3 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11556_0_0v (by simp) n11556_0_0t3
private theorem n11556_0_0j5 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11556_0_0v (by simp) n11556_0_0t5
private theorem n11556_0_0j6 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11556_0_0v (fun _ => activeSpan139) n11556_0_0t6
private theorem n11556_0_0j7 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11556_0_0v (by simp) n11556_0_0t7
private theorem n11556_0_0j8 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11556_0_0v (by simp) n11556_0_0t8
private theorem n11556_0_0j9 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11556_0_0v (by simp) n11556_0_0t9
private theorem n11556_0_0j4 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11556_valid endpointValue11557_valid endpointPass11556_4
private theorem n11556_0_0j10 : SpanFeatureComponent (atomOwner ⟨11556,by decide⟩) 139 (⟨98958409,141557760,by decide,by decide⟩ : ℚ) (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11556_valid endpointValue11557_valid endpointPass11556_10
theorem atomReplay11556 : Numerics.SpanFeatureBounds (atomOwner ⟨11556,by decide⟩) (atomSpan ⟨11556,by decide⟩) (atomLeft ⟨11556,by decide⟩) (atomRight ⟨11556,by decide⟩) := by
  have hs : atomSpan ⟨11556,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11556,by decide⟩ = (⟨98958409,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11556,by decide⟩ = (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11556_0_0j0
  · exact n11556_0_0j1
  · exact n11556_0_0j2
  · exact n11556_0_0j3
  · exact n11556_0_0j4
  · exact n11556_0_0j5
  · exact n11556_0_0j6
  · exact n11556_0_0j7
  · exact n11556_0_0j8
  · exact n11556_0_0j9
  · exact n11556_0_0j10
private theorem n11557_0_0j0 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11557_0_0v (by simp) n11557_0_0t0
private theorem n11557_0_0j1 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11557_0_0v (by simp) n11557_0_0t1
private theorem n11557_0_0j2 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11557_0_0v (by simp) n11557_0_0t2
private theorem n11557_0_0j3 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11557_0_0v (by simp) n11557_0_0t3
private theorem n11557_0_0j5 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11557_0_0v (by simp) n11557_0_0t5
private theorem n11557_0_0j6 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11557_0_0v (fun _ => activeSpan139) n11557_0_0t6
private theorem n11557_0_0j7 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11557_0_0v (by simp) n11557_0_0t7
private theorem n11557_0_0j8 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11557_0_0v (by simp) n11557_0_0t8
private theorem n11557_0_0j9 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11557_0_0v (by simp) n11557_0_0t9
private theorem n11557_0_0j4 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11557_valid endpointValue11558_valid endpointPass11557_4
private theorem n11557_0_0j10 : SpanFeatureComponent (atomOwner ⟨11557,by decide⟩) 139 (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) (⟨29321663,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11557_valid endpointValue11558_valid endpointPass11557_10
theorem atomReplay11557 : Numerics.SpanFeatureBounds (atomOwner ⟨11557,by decide⟩) (atomSpan ⟨11557,by decide⟩) (atomLeft ⟨11557,by decide⟩) (atomRight ⟨11557,by decide⟩) := by
  have hs : atomSpan ⟨11557,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11557,by decide⟩ = (⟨31667043979,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11557,by decide⟩ = (⟨29321663,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11557_0_0j0
  · exact n11557_0_0j1
  · exact n11557_0_0j2
  · exact n11557_0_0j3
  · exact n11557_0_0j4
  · exact n11557_0_0j5
  · exact n11557_0_0j6
  · exact n11557_0_0j7
  · exact n11557_0_0j8
  · exact n11557_0_0j9
  · exact n11557_0_0j10
private theorem n11558_0_0j0 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11558_0_0v (by simp) n11558_0_0t0
private theorem n11558_0_0j1 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11558_0_0v (by simp) n11558_0_0t1
private theorem n11558_0_0j2 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11558_0_0v (by simp) n11558_0_0t2
private theorem n11558_0_0j3 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11558_0_0v (by simp) n11558_0_0t3
private theorem n11558_0_0j5 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11558_0_0v (by simp) n11558_0_0t5
private theorem n11558_0_0j6 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11558_0_0v (fun _ => activeSpan139) n11558_0_0t6
private theorem n11558_0_0j7 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11558_0_0v (by simp) n11558_0_0t7
private theorem n11558_0_0j8 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11558_0_0v (by simp) n11558_0_0t8
private theorem n11558_0_0j9 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11558_0_0v (by simp) n11558_0_0t9
private theorem n11558_0_0j4 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11558_valid endpointValue11559_valid endpointPass11558_4
private theorem n11558_0_0j10 : SpanFeatureComponent (atomOwner ⟨11558,by decide⟩) 139 (⟨29321663,41943040,by decide,by decide⟩ : ℚ) (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11558_valid endpointValue11559_valid endpointPass11558_10
theorem atomReplay11558 : Numerics.SpanFeatureBounds (atomOwner ⟨11558,by decide⟩) (atomSpan ⟨11558,by decide⟩) (atomLeft ⟨11558,by decide⟩) (atomRight ⟨11558,by decide⟩) := by
  have hs : atomSpan ⟨11558,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11558,by decide⟩ = (⟨29321663,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11558,by decide⟩ = (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11558_0_0j0
  · exact n11558_0_0j1
  · exact n11558_0_0j2
  · exact n11558_0_0j3
  · exact n11558_0_0j4
  · exact n11558_0_0j5
  · exact n11558_0_0j6
  · exact n11558_0_0j7
  · exact n11558_0_0j8
  · exact n11558_0_0j9
  · exact n11558_0_0j10
private theorem n11559_0_0j0 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11559_0_0v (by simp) n11559_0_0t0
private theorem n11559_0_0j1 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11559_0_0v (by simp) n11559_0_0t1
private theorem n11559_0_0j2 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11559_0_0v (by simp) n11559_0_0t2
private theorem n11559_0_0j3 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11559_0_0v (by simp) n11559_0_0t3
private theorem n11559_0_0j5 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11559_0_0v (by simp) n11559_0_0t5
private theorem n11559_0_0j6 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11559_0_0v (fun _ => activeSpan139) n11559_0_0t6
private theorem n11559_0_0j7 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11559_0_0v (by simp) n11559_0_0t7
private theorem n11559_0_0j8 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11559_0_0v (by simp) n11559_0_0t8
private theorem n11559_0_0j9 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11559_0_0v (by simp) n11559_0_0t9
private theorem n11559_0_0j4 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11559_valid endpointValue11560_valid endpointPass11559_4
private theorem n11559_0_0j10 : SpanFeatureComponent (atomOwner ⟨11559,by decide⟩) 139 (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) (⟨7731469,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11559_valid endpointValue11560_valid endpointPass11559_10
theorem atomReplay11559 : Numerics.SpanFeatureBounds (atomOwner ⟨11559,by decide⟩) (atomSpan ⟨11559,by decide⟩) (atomLeft ⟨11559,by decide⟩) (atomRight ⟨11559,by decide⟩) := by
  have hs : atomSpan ⟨11559,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11559,by decide⟩ = (⟨31667747057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11559,by decide⟩ = (⟨7731469,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11559_0_0j0
  · exact n11559_0_0j1
  · exact n11559_0_0j2
  · exact n11559_0_0j3
  · exact n11559_0_0j4
  · exact n11559_0_0j5
  · exact n11559_0_0j6
  · exact n11559_0_0j7
  · exact n11559_0_0j8
  · exact n11559_0_0j9
  · exact n11559_0_0j10
private theorem n11560_0_0j0 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11560_0_0v (by simp) n11560_0_0t0
private theorem n11560_0_0j1 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11560_0_0v (by simp) n11560_0_0t1
private theorem n11560_0_0j2 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11560_0_0v (by simp) n11560_0_0t2
private theorem n11560_0_0j3 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11560_0_0v (by simp) n11560_0_0t3
private theorem n11560_0_0j5 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11560_0_0v (by simp) n11560_0_0t5
private theorem n11560_0_0j6 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11560_0_0v (fun _ => activeSpan139) n11560_0_0t6
private theorem n11560_0_0j7 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11560_0_0v (by simp) n11560_0_0t7
private theorem n11560_0_0j8 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11560_0_0v (by simp) n11560_0_0t8
private theorem n11560_0_0j9 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11560_0_0v (by simp) n11560_0_0t9
private theorem n11560_0_0j4 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11560_valid endpointValue11561_valid endpointPass11560_4
private theorem n11560_0_0j10 : SpanFeatureComponent (atomOwner ⟨11560,by decide⟩) 139 (⟨7731469,11059200,by decide,by decide⟩ : ℚ) (⟨234581081,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11560_valid endpointValue11561_valid endpointPass11560_10
theorem atomReplay11560 : Numerics.SpanFeatureBounds (atomOwner ⟨11560,by decide⟩) (atomSpan ⟨11560,by decide⟩) (atomLeft ⟨11560,by decide⟩) (atomRight ⟨11560,by decide⟩) := by
  have hs : atomSpan ⟨11560,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11560,by decide⟩ = (⟨7731469,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11560,by decide⟩ = (⟨234581081,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11560_0_0j0
  · exact n11560_0_0j1
  · exact n11560_0_0j2
  · exact n11560_0_0j3
  · exact n11560_0_0j4
  · exact n11560_0_0j5
  · exact n11560_0_0j6
  · exact n11560_0_0j7
  · exact n11560_0_0j8
  · exact n11560_0_0j9
  · exact n11560_0_0j10
private theorem n11561_0_0j0 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11561_0_0v (by simp) n11561_0_0t0
private theorem n11561_0_0j1 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11561_0_0v (by simp) n11561_0_0t1
private theorem n11561_0_0j2 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11561_0_0v (by simp) n11561_0_0t2
private theorem n11561_0_0j3 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11561_0_0v (by simp) n11561_0_0t3
private theorem n11561_0_0j5 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11561_0_0v (by simp) n11561_0_0t5
private theorem n11561_0_0j6 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11561_0_0v (fun _ => activeSpan139) n11561_0_0t6
private theorem n11561_0_0j7 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11561_0_0v (by simp) n11561_0_0t7
private theorem n11561_0_0j8 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11561_0_0v (by simp) n11561_0_0t8
private theorem n11561_0_0j9 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11561_0_0v (by simp) n11561_0_0t9
private theorem n11561_0_0j4 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11561_valid endpointValue11562_valid endpointPass11561_4
private theorem n11561_0_0j10 : SpanFeatureComponent (atomOwner ⟨11561,by decide⟩) 139 (⟨234581081,335544320,by decide,by decide⟩ : ℚ) (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11561_valid endpointValue11562_valid endpointPass11561_10
theorem atomReplay11561 : Numerics.SpanFeatureBounds (atomOwner ⟨11561,by decide⟩) (atomSpan ⟨11561,by decide⟩) (atomLeft ⟨11561,by decide⟩) (atomRight ⟨11561,by decide⟩) := by
  have hs : atomSpan ⟨11561,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11561,by decide⟩ = (⟨234581081,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11561,by decide⟩ = (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11561_0_0j0
  · exact n11561_0_0j1
  · exact n11561_0_0j2
  · exact n11561_0_0j3
  · exact n11561_0_0j4
  · exact n11561_0_0j5
  · exact n11561_0_0j6
  · exact n11561_0_0j7
  · exact n11561_0_0j8
  · exact n11561_0_0j9
  · exact n11561_0_0j10
private theorem n11562_0_0j0 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11562_0_0v (by simp) n11562_0_0t0
private theorem n11562_0_0j1 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11562_0_0v (by simp) n11562_0_0t1
private theorem n11562_0_0j2 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11562_0_0v (by simp) n11562_0_0t2
private theorem n11562_0_0j3 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11562_0_0v (by simp) n11562_0_0t3
private theorem n11562_0_0j5 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11562_0_0v (by simp) n11562_0_0t5
private theorem n11562_0_0j6 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11562_0_0v (fun _ => activeSpan139) n11562_0_0t6
private theorem n11562_0_0j7 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11562_0_0v (by simp) n11562_0_0t7
private theorem n11562_0_0j8 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11562_0_0v (by simp) n11562_0_0t8
private theorem n11562_0_0j9 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11562_0_0v (by simp) n11562_0_0t9
private theorem n11562_0_0j4 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11562_valid endpointValue11563_valid endpointPass11562_4
private theorem n11562_0_0j10 : SpanFeatureComponent (atomOwner ⟨11562,by decide⟩) 139 (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) (⟨18327249,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11562_valid endpointValue11563_valid endpointPass11562_10
theorem atomReplay11562 : Numerics.SpanFeatureBounds (atomOwner ⟨11562,by decide⟩) (atomSpan ⟨11562,by decide⟩) (atomLeft ⟨11562,by decide⟩) (atomRight ⟨11562,by decide⟩) := by
  have hs : atomSpan ⟨11562,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11562,by decide⟩ = (⟨3958599223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11562,by decide⟩ = (⟨18327249,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11562_0_0j0
  · exact n11562_0_0j1
  · exact n11562_0_0j2
  · exact n11562_0_0j3
  · exact n11562_0_0j4
  · exact n11562_0_0j5
  · exact n11562_0_0j6
  · exact n11562_0_0j7
  · exact n11562_0_0j8
  · exact n11562_0_0j9
  · exact n11562_0_0j10
private theorem n11563_0_0j0 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11563_0_0v (by simp) n11563_0_0t0
private theorem n11563_0_0j1 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11563_0_0v (by simp) n11563_0_0t1
private theorem n11563_0_0j2 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11563_0_0v (by simp) n11563_0_0t2
private theorem n11563_0_0j3 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11563_0_0v (by simp) n11563_0_0t3
private theorem n11563_0_0j5 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11563_0_0v (by simp) n11563_0_0t5
private theorem n11563_0_0j6 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11563_0_0v (fun _ => activeSpan139) n11563_0_0t6
private theorem n11563_0_0j7 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11563_0_0v (by simp) n11563_0_0t7
private theorem n11563_0_0j8 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11563_0_0v (by simp) n11563_0_0t8
private theorem n11563_0_0j9 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11563_0_0v (by simp) n11563_0_0t9
private theorem n11563_0_0j4 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11563_valid endpointValue11564_valid endpointPass11563_4
private theorem n11563_0_0j10 : SpanFeatureComponent (atomOwner ⟨11563,by decide⟩) 139 (⟨18327249,26214400,by decide,by decide⟩ : ℚ) (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11563_valid endpointValue11564_valid endpointPass11563_10
theorem atomReplay11563 : Numerics.SpanFeatureBounds (atomOwner ⟨11563,by decide⟩) (atomSpan ⟨11563,by decide⟩) (atomLeft ⟨11563,by decide⟩) (atomRight ⟨11563,by decide⟩) := by
  have hs : atomSpan ⟨11563,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11563,by decide⟩ = (⟨18327249,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11563,by decide⟩ = (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11563_0_0j0
  · exact n11563_0_0j1
  · exact n11563_0_0j2
  · exact n11563_0_0j3
  · exact n11563_0_0j4
  · exact n11563_0_0j5
  · exact n11563_0_0j6
  · exact n11563_0_0j7
  · exact n11563_0_0j8
  · exact n11563_0_0j9
  · exact n11563_0_0j10
private theorem n11564_0_0j0 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11564_0_0v (by simp) n11564_0_0t0
private theorem n11564_0_0j1 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11564_0_0v (by simp) n11564_0_0t1
private theorem n11564_0_0j2 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11564_0_0v (by simp) n11564_0_0t2
private theorem n11564_0_0j3 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11564_0_0v (by simp) n11564_0_0t3
private theorem n11564_0_0j5 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11564_0_0v (by simp) n11564_0_0t5
private theorem n11564_0_0j6 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11564_0_0v (fun _ => activeSpan139) n11564_0_0t6
private theorem n11564_0_0j7 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11564_0_0v (by simp) n11564_0_0t7
private theorem n11564_0_0j8 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11564_0_0v (by simp) n11564_0_0t8
private theorem n11564_0_0j9 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11564_0_0v (by simp) n11564_0_0t9
private theorem n11564_0_0j4 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11564_valid endpointValue11565_valid endpointPass11564_4
private theorem n11564_0_0j10 : SpanFeatureComponent (atomOwner ⟨11564,by decide⟩) 139 (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11564_valid endpointValue11565_valid endpointPass11564_10
theorem atomReplay11564 : Numerics.SpanFeatureBounds (atomOwner ⟨11564,by decide⟩) (atomSpan ⟨11564,by decide⟩) (atomLeft ⟨11564,by decide⟩) (atomRight ⟨11564,by decide⟩) := by
  have hs : atomSpan ⟨11564,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11564,by decide⟩ = (⟨31669830899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11564,by decide⟩ = (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11564_0_0j0
  · exact n11564_0_0j1
  · exact n11564_0_0j2
  · exact n11564_0_0j3
  · exact n11564_0_0j4
  · exact n11564_0_0j5
  · exact n11564_0_0j6
  · exact n11564_0_0j7
  · exact n11564_0_0j8
  · exact n11564_0_0j9
  · exact n11564_0_0j10
private theorem n11565_0_0j0 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11565_0_0v (by simp) n11565_0_0t0
private theorem n11565_0_0j1 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11565_0_0v (by simp) n11565_0_0t1
private theorem n11565_0_0j2 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11565_0_0v (by simp) n11565_0_0t2
private theorem n11565_0_0j3 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11565_0_0v (by simp) n11565_0_0t3
private theorem n11565_0_0j5 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11565_0_0v (by simp) n11565_0_0t5
private theorem n11565_0_0j6 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11565_0_0v (fun _ => activeSpan139) n11565_0_0t6
private theorem n11565_0_0j7 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11565_0_0v (by simp) n11565_0_0t7
private theorem n11565_0_0j8 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11565_0_0v (by simp) n11565_0_0t8
private theorem n11565_0_0j9 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11565_0_0v (by simp) n11565_0_0t9
private theorem n11565_0_0j4 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11565_valid endpointValue11566_valid endpointPass11565_4
private theorem n11565_0_0j10 : SpanFeatureComponent (atomOwner ⟨11565,by decide⟩) 139 (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11565_valid endpointValue11566_valid endpointPass11565_10
theorem atomReplay11565 : Numerics.SpanFeatureBounds (atomOwner ⟨11565,by decide⟩) (atomSpan ⟨11565,by decide⟩) (atomLeft ⟨11565,by decide⟩) (atomRight ⟨11565,by decide⟩) := by
  have hs : atomSpan ⟨11565,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11565,by decide⟩ = (⟨791754361,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11565,by decide⟩ = (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11565_0_0j0
  · exact n11565_0_0j1
  · exact n11565_0_0j2
  · exact n11565_0_0j3
  · exact n11565_0_0j4
  · exact n11565_0_0j5
  · exact n11565_0_0j6
  · exact n11565_0_0j7
  · exact n11565_0_0j8
  · exact n11565_0_0j9
  · exact n11565_0_0j10
private theorem n11566_0_0j0 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11566_0_0v (by simp) n11566_0_0t0
private theorem n11566_0_0j1 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11566_0_0v (by simp) n11566_0_0t1
private theorem n11566_0_0j2 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11566_0_0v (by simp) n11566_0_0t2
private theorem n11566_0_0j3 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11566_0_0v (by simp) n11566_0_0t3
private theorem n11566_0_0j5 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11566_0_0v (by simp) n11566_0_0t5
private theorem n11566_0_0j6 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11566_0_0v (fun _ => activeSpan139) n11566_0_0t6
private theorem n11566_0_0j7 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11566_0_0v (by simp) n11566_0_0t7
private theorem n11566_0_0j8 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11566_0_0v (by simp) n11566_0_0t8
private theorem n11566_0_0j9 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11566_0_0v (by simp) n11566_0_0t9
private theorem n11566_0_0j4 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11566_valid endpointValue11567_valid endpointPass11566_4
private theorem n11566_0_0j10 : SpanFeatureComponent (atomOwner ⟨11566,by decide⟩) 139 (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) (⟨12371429,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11566_valid endpointValue11567_valid endpointPass11566_10
theorem atomReplay11566 : Numerics.SpanFeatureBounds (atomOwner ⟨11566,by decide⟩) (atomSpan ⟨11566,by decide⟩) (atomLeft ⟨11566,by decide⟩) (atomRight ⟨11566,by decide⟩) := by
  have hs : atomSpan ⟨11566,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11566,by decide⟩ = (⟨1172982107,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11566,by decide⟩ = (⟨12371429,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11566_0_0j0
  · exact n11566_0_0j1
  · exact n11566_0_0j2
  · exact n11566_0_0j3
  · exact n11566_0_0j4
  · exact n11566_0_0j5
  · exact n11566_0_0j6
  · exact n11566_0_0j7
  · exact n11566_0_0j8
  · exact n11566_0_0j9
  · exact n11566_0_0j10
private theorem n11567_0_0j0 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11567_0_0v (by simp) n11567_0_0t0
private theorem n11567_0_0j1 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11567_0_0v (by simp) n11567_0_0t1
private theorem n11567_0_0j2 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11567_0_0v (by simp) n11567_0_0t2
private theorem n11567_0_0j3 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11567_0_0v (by simp) n11567_0_0t3
private theorem n11567_0_0j5 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11567_0_0v (by simp) n11567_0_0t5
private theorem n11567_0_0j6 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11567_0_0v (fun _ => activeSpan139) n11567_0_0t6
private theorem n11567_0_0j7 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11567_0_0v (by simp) n11567_0_0t7
private theorem n11567_0_0j8 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11567_0_0v (by simp) n11567_0_0t8
private theorem n11567_0_0j9 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11567_0_0v (by simp) n11567_0_0t9
private theorem n11567_0_0j4 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11567_valid endpointValue11568_valid endpointPass11567_4
private theorem n11567_0_0j10 : SpanFeatureComponent (atomOwner ⟨11567,by decide⟩) 139 (⟨12371429,17694720,by decide,by decide⟩ : ℚ) (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11567_valid endpointValue11568_valid endpointPass11567_10
theorem atomReplay11567 : Numerics.SpanFeatureBounds (atomOwner ⟨11567,by decide⟩) (atomSpan ⟨11567,by decide⟩) (atomLeft ⟨11567,by decide⟩) (atomRight ⟨11567,by decide⟩) := by
  have hs : atomSpan ⟨11567,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11567,by decide⟩ = (⟨12371429,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11567,by decide⟩ = (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11567_0_0j0
  · exact n11567_0_0j1
  · exact n11567_0_0j2
  · exact n11567_0_0j3
  · exact n11567_0_0j4
  · exact n11567_0_0j5
  · exact n11567_0_0j6
  · exact n11567_0_0j7
  · exact n11567_0_0j8
  · exact n11567_0_0j9
  · exact n11567_0_0j10
private theorem n11568_0_0j0 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11568_0_0v (by simp) n11568_0_0t0
private theorem n11568_0_0j1 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11568_0_0v (by simp) n11568_0_0t1
private theorem n11568_0_0j2 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11568_0_0v (by simp) n11568_0_0t2
private theorem n11568_0_0j3 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11568_0_0v (by simp) n11568_0_0t3
private theorem n11568_0_0j5 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11568_0_0v (by simp) n11568_0_0t5
private theorem n11568_0_0j6 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11568_0_0v (fun _ => activeSpan139) n11568_0_0t6
private theorem n11568_0_0j7 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11568_0_0v (by simp) n11568_0_0t7
private theorem n11568_0_0j8 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11568_0_0v (by simp) n11568_0_0t8
private theorem n11568_0_0j9 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11568_0_0v (by simp) n11568_0_0t9
private theorem n11568_0_0j4 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11568_valid endpointValue11569_valid endpointPass11568_4
private theorem n11568_0_0j10 : SpanFeatureComponent (atomOwner ⟨11568,by decide⟩) 139 (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) (⟨146627489,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11568_valid endpointValue11569_valid endpointPass11568_10
theorem atomReplay11568 : Numerics.SpanFeatureBounds (atomOwner ⟨11568,by decide⟩) (atomSpan ⟨11568,by decide⟩) (atomLeft ⟨11568,by decide⟩) (atomRight ⟨11568,by decide⟩) := by
  have hs : atomSpan ⟨11568,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11568,by decide⟩ = (⟨31671198487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11568,by decide⟩ = (⟨146627489,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11568_0_0j0
  · exact n11568_0_0j1
  · exact n11568_0_0j2
  · exact n11568_0_0j3
  · exact n11568_0_0j4
  · exact n11568_0_0j5
  · exact n11568_0_0j6
  · exact n11568_0_0j7
  · exact n11568_0_0j8
  · exact n11568_0_0j9
  · exact n11568_0_0j10
private theorem n11569_0_0j0 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11569_0_0v (by simp) n11569_0_0t0
private theorem n11569_0_0j1 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11569_0_0v (by simp) n11569_0_0t1
private theorem n11569_0_0j2 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11569_0_0v (by simp) n11569_0_0t2
private theorem n11569_0_0j3 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11569_0_0v (by simp) n11569_0_0t3
private theorem n11569_0_0j5 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11569_0_0v (by simp) n11569_0_0t5
private theorem n11569_0_0j6 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11569_0_0v (fun _ => activeSpan139) n11569_0_0t6
private theorem n11569_0_0j7 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11569_0_0v (by simp) n11569_0_0t7
private theorem n11569_0_0j8 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11569_0_0v (by simp) n11569_0_0t8
private theorem n11569_0_0j9 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11569_0_0v (by simp) n11569_0_0t9
private theorem n11569_0_0j4 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11569_valid endpointValue11570_valid endpointPass11569_4
private theorem n11569_0_0j10 : SpanFeatureComponent (atomOwner ⟨11569,by decide⟩) 139 (⟨146627489,209715200,by decide,by decide⟩ : ℚ) (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11569_valid endpointValue11570_valid endpointPass11569_10
theorem atomReplay11569 : Numerics.SpanFeatureBounds (atomOwner ⟨11569,by decide⟩) (atomSpan ⟨11569,by decide⟩) (atomLeft ⟨11569,by decide⟩) (atomRight ⟨11569,by decide⟩) := by
  have hs : atomSpan ⟨11569,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11569,by decide⟩ = (⟨146627489,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11569,by decide⟩ = (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11569_0_0j0
  · exact n11569_0_0j1
  · exact n11569_0_0j2
  · exact n11569_0_0j3
  · exact n11569_0_0j4
  · exact n11569_0_0j5
  · exact n11569_0_0j6
  · exact n11569_0_0j7
  · exact n11569_0_0j8
  · exact n11569_0_0j9
  · exact n11569_0_0j10
private theorem n11570_0_0j0 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11570_0_0v (by simp) n11570_0_0t0
private theorem n11570_0_0j1 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11570_0_0v (by simp) n11570_0_0t1
private theorem n11570_0_0j2 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11570_0_0v (by simp) n11570_0_0t2
private theorem n11570_0_0j3 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11570_0_0v (by simp) n11570_0_0t3
private theorem n11570_0_0j5 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11570_0_0v (by simp) n11570_0_0t5
private theorem n11570_0_0j6 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11570_0_0v (fun _ => activeSpan139) n11570_0_0t6
private theorem n11570_0_0j7 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11570_0_0v (by simp) n11570_0_0t7
private theorem n11570_0_0j8 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11570_0_0v (by simp) n11570_0_0t8
private theorem n11570_0_0j9 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11570_0_0v (by simp) n11570_0_0t9
private theorem n11570_0_0j4 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11570_valid endpointValue11571_valid endpointPass11570_4
private theorem n11570_0_0j10 : SpanFeatureComponent (atomOwner ⟨11570,by decide⟩) 139 (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) (⟨494878321,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11570_valid endpointValue11571_valid endpointPass11570_10
theorem atomReplay11570 : Numerics.SpanFeatureBounds (atomOwner ⟨11570,by decide⟩) (atomSpan ⟨11570,by decide⟩) (atomLeft ⟨11570,by decide⟩) (atomRight ⟨11570,by decide⟩) := by
  have hs : atomSpan ⟨11570,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11570,by decide⟩ = (⟨6334375129,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11570,by decide⟩ = (⟨494878321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11570_0_0j0
  · exact n11570_0_0j1
  · exact n11570_0_0j2
  · exact n11570_0_0j3
  · exact n11570_0_0j4
  · exact n11570_0_0j5
  · exact n11570_0_0j6
  · exact n11570_0_0j7
  · exact n11570_0_0j8
  · exact n11570_0_0j9
  · exact n11570_0_0j10
private theorem n11571_0_0j0 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11571_0_0v (by simp) n11571_0_0t0
private theorem n11571_0_0j1 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11571_0_0v (by simp) n11571_0_0t1
private theorem n11571_0_0j2 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11571_0_0v (by simp) n11571_0_0t2
private theorem n11571_0_0j3 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11571_0_0v (by simp) n11571_0_0t3
private theorem n11571_0_0j5 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11571_0_0v (by simp) n11571_0_0t5
private theorem n11571_0_0j6 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11571_0_0v (fun _ => activeSpan139) n11571_0_0t6
private theorem n11571_0_0j7 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11571_0_0v (by simp) n11571_0_0t7
private theorem n11571_0_0j8 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11571_0_0v (by simp) n11571_0_0t8
private theorem n11571_0_0j9 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11571_0_0v (by simp) n11571_0_0t9
private theorem n11571_0_0j4 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11571_valid endpointValue11572_valid endpointPass11571_4
private theorem n11571_0_0j10 : SpanFeatureComponent (atomOwner ⟨11571,by decide⟩) 139 (⟨494878321,707788800,by decide,by decide⟩ : ℚ) (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11571_valid endpointValue11572_valid endpointPass11571_10
theorem atomReplay11571 : Numerics.SpanFeatureBounds (atomOwner ⟨11571,by decide⟩) (atomSpan ⟨11571,by decide⟩) (atomLeft ⟨11571,by decide⟩) (atomRight ⟨11571,by decide⟩) := by
  have hs : atomSpan ⟨11571,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11571,by decide⟩ = (⟨494878321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11571,by decide⟩ = (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11571_0_0j0
  · exact n11571_0_0j1
  · exact n11571_0_0j2
  · exact n11571_0_0j3
  · exact n11571_0_0j4
  · exact n11571_0_0j5
  · exact n11571_0_0j6
  · exact n11571_0_0j7
  · exact n11571_0_0j8
  · exact n11571_0_0j9
  · exact n11571_0_0j10
private theorem n11572_0_0j0 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11572_0_0v (by simp) n11572_0_0t0
private theorem n11572_0_0j1 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11572_0_0v (by simp) n11572_0_0t1
private theorem n11572_0_0j2 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11572_0_0v (by simp) n11572_0_0t2
private theorem n11572_0_0j3 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11572_0_0v (by simp) n11572_0_0t3
private theorem n11572_0_0j5 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11572_0_0v (by simp) n11572_0_0t5
private theorem n11572_0_0j6 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11572_0_0v (fun _ => activeSpan139) n11572_0_0t6
private theorem n11572_0_0j7 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11572_0_0v (by simp) n11572_0_0t7
private theorem n11572_0_0j8 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11572_0_0v (by simp) n11572_0_0t8
private theorem n11572_0_0j9 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11572_0_0v (by simp) n11572_0_0t9
private theorem n11572_0_0j4 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11572_valid endpointValue11573_valid endpointPass11572_4
private theorem n11572_0_0j10 : SpanFeatureComponent (atomOwner ⟨11572,by decide⟩) 139 (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11572_valid endpointValue11573_valid endpointPass11572_10
theorem atomReplay11572 : Numerics.SpanFeatureBounds (atomOwner ⟨11572,by decide⟩) (atomSpan ⟨11572,by decide⟩) (atomLeft ⟨11572,by decide⟩) (atomRight ⟨11572,by decide⟩) := by
  have hs : atomSpan ⟨11572,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11572,by decide⟩ = (⟨3959110369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11572,by decide⟩ = (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11572_0_0j0
  · exact n11572_0_0j1
  · exact n11572_0_0j2
  · exact n11572_0_0j3
  · exact n11572_0_0j4
  · exact n11572_0_0j5
  · exact n11572_0_0j6
  · exact n11572_0_0j7
  · exact n11572_0_0j8
  · exact n11572_0_0j9
  · exact n11572_0_0j10
private theorem n11573_0_0j0 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11573_0_0v (by simp) n11573_0_0t0
private theorem n11573_0_0j1 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11573_0_0v (by simp) n11573_0_0t1
private theorem n11573_0_0j2 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11573_0_0v (by simp) n11573_0_0t2
private theorem n11573_0_0j3 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11573_0_0v (by simp) n11573_0_0t3
private theorem n11573_0_0j5 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11573_0_0v (by simp) n11573_0_0t5
private theorem n11573_0_0j6 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11573_0_0v (fun _ => activeSpan139) n11573_0_0t6
private theorem n11573_0_0j7 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11573_0_0v (by simp) n11573_0_0t7
private theorem n11573_0_0j8 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11573_0_0v (by simp) n11573_0_0t8
private theorem n11573_0_0j9 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11573_0_0v (by simp) n11573_0_0t9
private theorem n11573_0_0j4 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11573_valid endpointValue11574_valid endpointPass11573_4
private theorem n11573_0_0j10 : SpanFeatureComponent (atomOwner ⟨11573,by decide⟩) 139 (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) (⟨179,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11573_valid endpointValue11574_valid endpointPass11573_10
theorem atomReplay11573 : Numerics.SpanFeatureBounds (atomOwner ⟨11573,by decide⟩) (atomSpan ⟨11573,by decide⟩) (atomLeft ⟨11573,by decide⟩) (atomRight ⟨11573,by decide⟩) := by
  have hs : atomSpan ⟨11573,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11573,by decide⟩ = (⟨31673216449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11573,by decide⟩ = (⟨179,256,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11573_0_0j0
  · exact n11573_0_0j1
  · exact n11573_0_0j2
  · exact n11573_0_0j3
  · exact n11573_0_0j4
  · exact n11573_0_0j5
  · exact n11573_0_0j6
  · exact n11573_0_0j7
  · exact n11573_0_0j8
  · exact n11573_0_0j9
  · exact n11573_0_0j10
private theorem n11574_0_0j0 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11574_0_0v (by simp) n11574_0_0t0
private theorem n11574_0_0j1 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11574_0_0v (by simp) n11574_0_0t1
private theorem n11574_0_0j2 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11574_0_0v (by simp) n11574_0_0t2
private theorem n11574_0_0j3 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11574_0_0v (by simp) n11574_0_0t3
private theorem n11574_0_0j5 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11574_0_0v (by simp) n11574_0_0t5
private theorem n11574_0_0j6 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11574_0_0v (fun _ => activeSpan139) n11574_0_0t6
private theorem n11574_0_0j7 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11574_0_0v (by simp) n11574_0_0t7
private theorem n11574_0_0j8 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11574_0_0v (by simp) n11574_0_0t8
private theorem n11574_0_0j9 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11574_0_0v (by simp) n11574_0_0t9
private theorem n11574_0_0j4 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11574_valid endpointValue11575_valid endpointPass11574_4
private theorem n11574_0_0j10 : SpanFeatureComponent (atomOwner ⟨11574,by decide⟩) 139 (⟨179,256,by decide,by decide⟩ : ℚ) (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11574_valid endpointValue11575_valid endpointPass11574_10
theorem atomReplay11574 : Numerics.SpanFeatureBounds (atomOwner ⟨11574,by decide⟩) (atomSpan ⟨11574,by decide⟩) (atomLeft ⟨11574,by decide⟩) (atomRight ⟨11574,by decide⟩) := by
  have hs : atomSpan ⟨11574,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11574,by decide⟩ = (⟨179,256,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11574,by decide⟩ = (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11574_0_0j0
  · exact n11574_0_0j1
  · exact n11574_0_0j2
  · exact n11574_0_0j3
  · exact n11574_0_0j4
  · exact n11574_0_0j5
  · exact n11574_0_0j6
  · exact n11574_0_0j7
  · exact n11574_0_0j8
  · exact n11574_0_0j9
  · exact n11574_0_0j10
private theorem n11575_0_0j0 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11575_0_0v (by simp) n11575_0_0t0
private theorem n11575_0_0j1 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11575_0_0v (by simp) n11575_0_0t1
private theorem n11575_0_0j2 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11575_0_0v (by simp) n11575_0_0t2
private theorem n11575_0_0j3 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11575_0_0v (by simp) n11575_0_0t3
private theorem n11575_0_0j5 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11575_0_0v (by simp) n11575_0_0t5
private theorem n11575_0_0j6 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11575_0_0v (fun _ => activeSpan139) n11575_0_0t6
private theorem n11575_0_0j7 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11575_0_0v (by simp) n11575_0_0t7
private theorem n11575_0_0j8 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11575_0_0v (by simp) n11575_0_0t8
private theorem n11575_0_0j9 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11575_0_0v (by simp) n11575_0_0t9
private theorem n11575_0_0j4 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11575_valid endpointValue11576_valid endpointPass11575_4
private theorem n11575_0_0j10 : SpanFeatureComponent (atomOwner ⟨11575,by decide⟩) 139 (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11575_valid endpointValue11576_valid endpointPass11575_10
theorem atomReplay11575 : Numerics.SpanFeatureBounds (atomOwner ⟨11575,by decide⟩) (atomSpan ⟨11575,by decide⟩) (atomLeft ⟨11575,by decide⟩) (atomRight ⟨11575,by decide⟩) := by
  have hs : atomSpan ⟨11575,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11575,by decide⟩ = (⟨31673879999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11575,by decide⟩ = (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11575_0_0j0
  · exact n11575_0_0j1
  · exact n11575_0_0j2
  · exact n11575_0_0j3
  · exact n11575_0_0j4
  · exact n11575_0_0j5
  · exact n11575_0_0j6
  · exact n11575_0_0j7
  · exact n11575_0_0j8
  · exact n11575_0_0j9
  · exact n11575_0_0j10
private theorem n11576_0_0j0 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11576_0_0v (by simp) n11576_0_0t0
private theorem n11576_0_0j1 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11576_0_0v (by simp) n11576_0_0t1
private theorem n11576_0_0j2 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11576_0_0v (by simp) n11576_0_0t2
private theorem n11576_0_0j3 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11576_0_0v (by simp) n11576_0_0t3
private theorem n11576_0_0j5 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11576_0_0v (by simp) n11576_0_0t5
private theorem n11576_0_0j6 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11576_0_0v (fun _ => activeSpan139) n11576_0_0t6
private theorem n11576_0_0j7 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11576_0_0v (by simp) n11576_0_0t7
private theorem n11576_0_0j8 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11576_0_0v (by simp) n11576_0_0t8
private theorem n11576_0_0j9 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11576_0_0v (by simp) n11576_0_0t9
private theorem n11576_0_0j4 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11576_valid endpointValue11577_valid endpointPass11576_4
private theorem n11576_0_0j10 : SpanFeatureComponent (atomOwner ⟨11576,by decide⟩) 139 (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11576_valid endpointValue11577_valid endpointPass11576_10
theorem atomReplay11576 : Numerics.SpanFeatureBounds (atomOwner ⟨11576,by decide⟩) (atomSpan ⟨11576,by decide⟩) (atomLeft ⟨11576,by decide⟩) (atomRight ⟨11576,by decide⟩) := by
  have hs : atomSpan ⟨11576,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11576,by decide⟩ = (⟨791855251,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11576,by decide⟩ = (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11576_0_0j0
  · exact n11576_0_0j1
  · exact n11576_0_0j2
  · exact n11576_0_0j3
  · exact n11576_0_0j4
  · exact n11576_0_0j5
  · exact n11576_0_0j6
  · exact n11576_0_0j7
  · exact n11576_0_0j8
  · exact n11576_0_0j9
  · exact n11576_0_0j10
private theorem n11577_0_0j0 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11577_0_0v (by simp) n11577_0_0t0
private theorem n11577_0_0j1 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11577_0_0v (by simp) n11577_0_0t1
private theorem n11577_0_0j2 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11577_0_0v (by simp) n11577_0_0t2
private theorem n11577_0_0j3 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11577_0_0v (by simp) n11577_0_0t3
private theorem n11577_0_0j5 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11577_0_0v (by simp) n11577_0_0t5
private theorem n11577_0_0j6 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11577_0_0v (fun _ => activeSpan139) n11577_0_0t6
private theorem n11577_0_0j7 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11577_0_0v (by simp) n11577_0_0t7
private theorem n11577_0_0j8 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11577_0_0v (by simp) n11577_0_0t8
private theorem n11577_0_0j9 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11577_0_0v (by simp) n11577_0_0t9
private theorem n11577_0_0j4 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11577_valid endpointValue11578_valid endpointPass11577_4
private theorem n11577_0_0j10 : SpanFeatureComponent (atomOwner ⟨11577,by decide⟩) 139 (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) (⟨494919791,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11577_valid endpointValue11578_valid endpointPass11577_10
theorem atomReplay11577 : Numerics.SpanFeatureBounds (atomOwner ⟨11577,by decide⟩) (atomSpan ⟨11577,by decide⟩) (atomLeft ⟨11577,by decide⟩) (atomRight ⟨11577,by decide⟩) := by
  have hs : atomSpan ⟨11577,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11577,by decide⟩ = (⟨1173131071,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11577,by decide⟩ = (⟨494919791,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11577_0_0j0
  · exact n11577_0_0j1
  · exact n11577_0_0j2
  · exact n11577_0_0j3
  · exact n11577_0_0j4
  · exact n11577_0_0j5
  · exact n11577_0_0j6
  · exact n11577_0_0j7
  · exact n11577_0_0j8
  · exact n11577_0_0j9
  · exact n11577_0_0j10
private theorem n11578_0_0j0 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11578_0_0v (by simp) n11578_0_0t0
private theorem n11578_0_0j1 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11578_0_0v (by simp) n11578_0_0t1
private theorem n11578_0_0j2 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11578_0_0v (by simp) n11578_0_0t2
private theorem n11578_0_0j3 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11578_0_0v (by simp) n11578_0_0t3
private theorem n11578_0_0j5 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11578_0_0v (by simp) n11578_0_0t5
private theorem n11578_0_0j6 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11578_0_0v (fun _ => activeSpan139) n11578_0_0t6
private theorem n11578_0_0j7 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11578_0_0v (by simp) n11578_0_0t7
private theorem n11578_0_0j8 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11578_0_0v (by simp) n11578_0_0t8
private theorem n11578_0_0j9 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11578_0_0v (by simp) n11578_0_0t9
private theorem n11578_0_0j4 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11578_valid endpointValue11579_valid endpointPass11578_4
private theorem n11578_0_0j10 : SpanFeatureComponent (atomOwner ⟨11578,by decide⟩) 139 (⟨494919791,707788800,by decide,by decide⟩ : ℚ) (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11578_valid endpointValue11579_valid endpointPass11578_10
theorem atomReplay11578 : Numerics.SpanFeatureBounds (atomOwner ⟨11578,by decide⟩) (atomSpan ⟨11578,by decide⟩) (atomLeft ⟨11578,by decide⟩) (atomRight ⟨11578,by decide⟩) := by
  have hs : atomSpan ⟨11578,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11578,by decide⟩ = (⟨494919791,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11578,by decide⟩ = (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11578_0_0j0
  · exact n11578_0_0j1
  · exact n11578_0_0j2
  · exact n11578_0_0j3
  · exact n11578_0_0j4
  · exact n11578_0_0j5
  · exact n11578_0_0j6
  · exact n11578_0_0j7
  · exact n11578_0_0j8
  · exact n11578_0_0j9
  · exact n11578_0_0j10
private theorem n11579_0_0j0 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11579_0_0v (by simp) n11579_0_0t0
private theorem n11579_0_0j1 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11579_0_0v (by simp) n11579_0_0t1
private theorem n11579_0_0j2 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11579_0_0v (by simp) n11579_0_0t2
private theorem n11579_0_0j3 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11579_0_0v (by simp) n11579_0_0t3
private theorem n11579_0_0j5 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11579_0_0v (by simp) n11579_0_0t5
private theorem n11579_0_0j6 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11579_0_0v (fun _ => activeSpan139) n11579_0_0t6
private theorem n11579_0_0j7 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11579_0_0v (by simp) n11579_0_0t7
private theorem n11579_0_0j8 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11579_0_0v (by simp) n11579_0_0t8
private theorem n11579_0_0j9 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11579_0_0v (by simp) n11579_0_0t9
private theorem n11579_0_0j4 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11579_valid endpointValue11580_valid endpointPass11579_4
private theorem n11579_0_0j10 : SpanFeatureComponent (atomOwner ⟨11579,by decide⟩) 139 (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) (⟨146645919,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11579_valid endpointValue11580_valid endpointPass11579_10
theorem atomReplay11579 : Numerics.SpanFeatureBounds (atomOwner ⟨11579,by decide⟩) (atomSpan ⟨11579,by decide⟩) (atomLeft ⟨11579,by decide⟩) (atomRight ⟨11579,by decide⟩) := by
  have hs : atomSpan ⟨11579,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11579,by decide⟩ = (⟨6335038631,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11579,by decide⟩ = (⟨146645919,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11579_0_0j0
  · exact n11579_0_0j1
  · exact n11579_0_0j2
  · exact n11579_0_0j3
  · exact n11579_0_0j4
  · exact n11579_0_0j5
  · exact n11579_0_0j6
  · exact n11579_0_0j7
  · exact n11579_0_0j8
  · exact n11579_0_0j9
  · exact n11579_0_0j10
private theorem n11580_0_0j0 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11580_0_0v (by simp) n11580_0_0t0
private theorem n11580_0_0j1 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11580_0_0v (by simp) n11580_0_0t1
private theorem n11580_0_0j2 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11580_0_0v (by simp) n11580_0_0t2
private theorem n11580_0_0j3 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11580_0_0v (by simp) n11580_0_0t3
private theorem n11580_0_0j5 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11580_0_0v (by simp) n11580_0_0t5
private theorem n11580_0_0j6 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11580_0_0v (fun _ => activeSpan139) n11580_0_0t6
private theorem n11580_0_0j7 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11580_0_0v (by simp) n11580_0_0t7
private theorem n11580_0_0j8 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11580_0_0v (by simp) n11580_0_0t8
private theorem n11580_0_0j9 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11580_0_0v (by simp) n11580_0_0t9
private theorem n11580_0_0j4 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11580_valid endpointValue11581_valid endpointPass11580_4
private theorem n11580_0_0j10 : SpanFeatureComponent (atomOwner ⟨11580,by decide⟩) 139 (⟨146645919,209715200,by decide,by decide⟩ : ℚ) (⟨61867511,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11580_valid endpointValue11581_valid endpointPass11580_10
theorem atomReplay11580 : Numerics.SpanFeatureBounds (atomOwner ⟨11580,by decide⟩) (atomSpan ⟨11580,by decide⟩) (atomLeft ⟨11580,by decide⟩) (atomRight ⟨11580,by decide⟩) := by
  have hs : atomSpan ⟨11580,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11580,by decide⟩ = (⟨146645919,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11580,by decide⟩ = (⟨61867511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11580_0_0j0
  · exact n11580_0_0j1
  · exact n11580_0_0j2
  · exact n11580_0_0j3
  · exact n11580_0_0j4
  · exact n11580_0_0j5
  · exact n11580_0_0j6
  · exact n11580_0_0j7
  · exact n11580_0_0j8
  · exact n11580_0_0j9
  · exact n11580_0_0j10
private theorem n11581_0_0j0 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11581_0_0v (by simp) n11581_0_0t0
private theorem n11581_0_0j1 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11581_0_0v (by simp) n11581_0_0t1
private theorem n11581_0_0j2 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11581_0_0v (by simp) n11581_0_0t2
private theorem n11581_0_0j3 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11581_0_0v (by simp) n11581_0_0t3
private theorem n11581_0_0j5 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11581_0_0v (by simp) n11581_0_0t5
private theorem n11581_0_0j6 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11581_0_0v (fun _ => activeSpan139) n11581_0_0t6
private theorem n11581_0_0j7 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11581_0_0v (by simp) n11581_0_0t7
private theorem n11581_0_0j8 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11581_0_0v (by simp) n11581_0_0t8
private theorem n11581_0_0j9 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11581_0_0v (by simp) n11581_0_0t9
private theorem n11581_0_0j4 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11581_valid endpointValue11582_valid endpointPass11581_4
private theorem n11581_0_0j10 : SpanFeatureComponent (atomOwner ⟨11581,by decide⟩) 139 (⟨61867511,88473600,by decide,by decide⟩ : ℚ) (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11581_valid endpointValue11582_valid endpointPass11581_10
theorem atomReplay11581 : Numerics.SpanFeatureBounds (atomOwner ⟨11581,by decide⟩) (atomSpan ⟨11581,by decide⟩) (atomLeft ⟨11581,by decide⟩) (atomRight ⟨11581,by decide⟩) := by
  have hs : atomSpan ⟨11581,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11581,by decide⟩ = (⟨61867511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11581,by decide⟩ = (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11581_0_0j0
  · exact n11581_0_0j1
  · exact n11581_0_0j2
  · exact n11581_0_0j3
  · exact n11581_0_0j4
  · exact n11581_0_0j5
  · exact n11581_0_0j6
  · exact n11581_0_0j7
  · exact n11581_0_0j8
  · exact n11581_0_0j9
  · exact n11581_0_0j10
private theorem n11582_0_0j0 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11582_0_0v (by simp) n11582_0_0t0
private theorem n11582_0_0j1 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11582_0_0v (by simp) n11582_0_0t1
private theorem n11582_0_0j2 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11582_0_0v (by simp) n11582_0_0t2
private theorem n11582_0_0j3 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11582_0_0v (by simp) n11582_0_0t3
private theorem n11582_0_0j5 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11582_0_0v (by simp) n11582_0_0t5
private theorem n11582_0_0j6 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11582_0_0v (fun _ => activeSpan139) n11582_0_0t6
private theorem n11582_0_0j7 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11582_0_0v (by simp) n11582_0_0t7
private theorem n11582_0_0j8 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11582_0_0v (by simp) n11582_0_0t8
private theorem n11582_0_0j9 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11582_0_0v (by simp) n11582_0_0t9
private theorem n11582_0_0j4 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11582_valid endpointValue11583_valid endpointPass11582_4
private theorem n11582_0_0j10 : SpanFeatureComponent (atomOwner ⟨11582,by decide⟩) 139 (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11582_valid endpointValue11583_valid endpointPass11582_10
theorem atomReplay11582 : Numerics.SpanFeatureBounds (atomOwner ⟨11582,by decide⟩) (atomSpan ⟨11582,by decide⟩) (atomLeft ⟨11582,by decide⟩) (atomRight ⟨11582,by decide⟩) := by
  have hs : atomSpan ⟨11582,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11582,by decide⟩ = (⟨1173203237,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11582,by decide⟩ = (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11582_0_0j0
  · exact n11582_0_0j1
  · exact n11582_0_0j2
  · exact n11582_0_0j3
  · exact n11582_0_0j4
  · exact n11582_0_0j5
  · exact n11582_0_0j6
  · exact n11582_0_0j7
  · exact n11582_0_0j8
  · exact n11582_0_0j9
  · exact n11582_0_0j10
private theorem n11583_0_0j0 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11583_0_0v (by simp) n11583_0_0t0
private theorem n11583_0_0j1 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11583_0_0v (by simp) n11583_0_0t1
private theorem n11583_0_0j2 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11583_0_0v (by simp) n11583_0_0t2
private theorem n11583_0_0j3 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11583_0_0v (by simp) n11583_0_0t3
private theorem n11583_0_0j5 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11583_0_0v (by simp) n11583_0_0t5
private theorem n11583_0_0j6 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11583_0_0v (fun _ => activeSpan139) n11583_0_0t6
private theorem n11583_0_0j7 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11583_0_0v (by simp) n11583_0_0t7
private theorem n11583_0_0j8 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11583_0_0v (by simp) n11583_0_0t8
private theorem n11583_0_0j9 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11583_0_0v (by simp) n11583_0_0t9
private theorem n11583_0_0j4 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11583_valid endpointValue11584_valid endpointPass11583_4
private theorem n11583_0_0j10 : SpanFeatureComponent (atomOwner ⟨11583,by decide⟩) 139 (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11583_valid endpointValue11584_valid endpointPass11583_10
theorem atomReplay11583 : Numerics.SpanFeatureBounds (atomOwner ⟨11583,by decide⟩) (atomSpan ⟨11583,by decide⟩) (atomLeft ⟨11583,by decide⟩) (atomRight ⟨11583,by decide⟩) := by
  have hs : atomSpan ⟨11583,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11583,by decide⟩ = (⟨791920199,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11583,by decide⟩ = (⟨31677127309,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11583_0_0j0
  · exact n11583_0_0j1
  · exact n11583_0_0j2
  · exact n11583_0_0j3
  · exact n11583_0_0j4
  · exact n11583_0_0j5
  · exact n11583_0_0j6
  · exact n11583_0_0j7
  · exact n11583_0_0j8
  · exact n11583_0_0j9
  · exact n11583_0_0j10

theorem replayPart361 : CoversIndices AtomReplayed 11552 11584 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11552 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11552
  · intro h
    exact atomReplay11553
  · intro h
    exact atomReplay11554
  · intro h
    exact atomReplay11555
  · intro h
    exact atomReplay11556
  · intro h
    exact atomReplay11557
  · intro h
    exact atomReplay11558
  · intro h
    exact atomReplay11559
  · intro h
    exact atomReplay11560
  · intro h
    exact atomReplay11561
  · intro h
    exact atomReplay11562
  · intro h
    exact atomReplay11563
  · intro h
    exact atomReplay11564
  · intro h
    exact atomReplay11565
  · intro h
    exact atomReplay11566
  · intro h
    exact atomReplay11567
  · intro h
    exact atomReplay11568
  · intro h
    exact atomReplay11569
  · intro h
    exact atomReplay11570
  · intro h
    exact atomReplay11571
  · intro h
    exact atomReplay11572
  · intro h
    exact atomReplay11573
  · intro h
    exact atomReplay11574
  · intro h
    exact atomReplay11575
  · intro h
    exact atomReplay11576
  · intro h
    exact atomReplay11577
  · intro h
    exact atomReplay11578
  · intro h
    exact atomReplay11579
  · intro h
    exact atomReplay11580
  · intro h
    exact atomReplay11581
  · intro h
    exact atomReplay11582
  · intro h
    exact atomReplay11583
end Frankl.CertificateFeature
