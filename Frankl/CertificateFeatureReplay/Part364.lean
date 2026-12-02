import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part364
import Frankl.CertificateFeatureReplay.Part362
import Frankl.CertificateActiveSets.Part034
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11648_0_0j0 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11648_0_0v (by simp) n11648_0_0t0
private theorem n11648_0_0j1 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11648_0_0v (by simp) n11648_0_0t1
private theorem n11648_0_0j2 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11648_0_0v (by simp) n11648_0_0t2
private theorem n11648_0_0j3 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11648_0_0v (by simp) n11648_0_0t3
private theorem n11648_0_0j5 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11648_0_0v (by simp) n11648_0_0t5
private theorem n11648_0_0j6 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11648_0_0v (fun _ => activeSpan139) n11648_0_0t6
private theorem n11648_0_0j7 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11648_0_0v (by simp) n11648_0_0t7
private theorem n11648_0_0j8 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11648_0_0v (by simp) n11648_0_0t8
private theorem n11648_0_0j9 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11648_0_0v (by simp) n11648_0_0t9
private theorem n11648_0_0j4 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11648_valid endpointValue11649_valid endpointPass11648_4
private theorem n11648_0_0j10 : SpanFeatureComponent (atomOwner ⟨11648,by decide⟩) 139 (⟨146778739,209715200,by decide,by decide⟩ : ℚ) (⟨120943,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11648_valid endpointValue11649_valid endpointPass11648_10
theorem atomReplay11648 : Numerics.SpanFeatureBounds (atomOwner ⟨11648,by decide⟩) (atomSpan ⟨11648,by decide⟩) (atomLeft ⟨11648,by decide⟩) (atomRight ⟨11648,by decide⟩) := by
  have hs : atomSpan ⟨11648,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11648,by decide⟩ = (⟨146778739,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11648,by decide⟩ = (⟨120943,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11648_0_0j0
  · exact n11648_0_0j1
  · exact n11648_0_0j2
  · exact n11648_0_0j3
  · exact n11648_0_0j4
  · exact n11648_0_0j5
  · exact n11648_0_0j6
  · exact n11648_0_0j7
  · exact n11648_0_0j8
  · exact n11648_0_0j9
  · exact n11648_0_0j10
private theorem n11649_0_0j0 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11649_0_0v (by simp) n11649_0_0t0
private theorem n11649_0_0j1 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11649_0_0v (by simp) n11649_0_0t1
private theorem n11649_0_0j2 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11649_0_0v (by simp) n11649_0_0t2
private theorem n11649_0_0j3 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11649_0_0v (by simp) n11649_0_0t3
private theorem n11649_0_0j5 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11649_0_0v (by simp) n11649_0_0t5
private theorem n11649_0_0j6 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11649_0_0v (fun _ => activeSpan139) n11649_0_0t6
private theorem n11649_0_0j7 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11649_0_0v (by simp) n11649_0_0t7
private theorem n11649_0_0j8 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11649_0_0v (by simp) n11649_0_0t8
private theorem n11649_0_0j9 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11649_0_0v (by simp) n11649_0_0t9
private theorem n11649_0_0j4 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11649_valid endpointValue11650_valid endpointPass11649_4
private theorem n11649_0_0j10 : SpanFeatureComponent (atomOwner ⟨11649,by decide⟩) 139 (⟨120943,172800,by decide,by decide⟩ : ℚ) (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11649_valid endpointValue11650_valid endpointPass11649_10
theorem atomReplay11649 : Numerics.SpanFeatureBounds (atomOwner ⟨11649,by decide⟩) (atomSpan ⟨11649,by decide⟩) (atomLeft ⟨11649,by decide⟩) (atomRight ⟨11649,by decide⟩) := by
  have hs : atomSpan ⟨11649,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11649,by decide⟩ = (⟨120943,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11649,by decide⟩ = (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11649_0_0j0
  · exact n11649_0_0j1
  · exact n11649_0_0j2
  · exact n11649_0_0j3
  · exact n11649_0_0j4
  · exact n11649_0_0j5
  · exact n11649_0_0j6
  · exact n11649_0_0j7
  · exact n11649_0_0j8
  · exact n11649_0_0j9
  · exact n11649_0_0j10
private theorem n11650_0_0j0 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11650_0_0v (by simp) n11650_0_0t0
private theorem n11650_0_0j1 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11650_0_0v (by simp) n11650_0_0t1
private theorem n11650_0_0j2 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11650_0_0v (by simp) n11650_0_0t2
private theorem n11650_0_0j3 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11650_0_0v (by simp) n11650_0_0t3
private theorem n11650_0_0j5 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11650_0_0v (by simp) n11650_0_0t5
private theorem n11650_0_0j6 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11650_0_0v (fun _ => activeSpan139) n11650_0_0t6
private theorem n11650_0_0j7 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11650_0_0v (by simp) n11650_0_0t7
private theorem n11650_0_0j8 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11650_0_0v (by simp) n11650_0_0t8
private theorem n11650_0_0j9 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11650_0_0v (by simp) n11650_0_0t9
private theorem n11650_0_0j4 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11650_valid endpointValue11651_valid endpointPass11650_4
private theorem n11650_0_0j10 : SpanFeatureComponent (atomOwner ⟨11650,by decide⟩) 139 (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) (⟨3669561,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11650_valid endpointValue11651_valid endpointPass11650_10
theorem atomReplay11650 : Numerics.SpanFeatureBounds (atomOwner ⟨11650,by decide⟩) (atomSpan ⟨11650,by decide⟩) (atomLeft ⟨11650,by decide⟩) (atomRight ⟨11650,by decide⟩) := by
  have hs : atomSpan ⟨11650,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11650,by decide⟩ = (⟨792618707,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11650,by decide⟩ = (⟨3669561,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11650_0_0j0
  · exact n11650_0_0j1
  · exact n11650_0_0j2
  · exact n11650_0_0j3
  · exact n11650_0_0j4
  · exact n11650_0_0j5
  · exact n11650_0_0j6
  · exact n11650_0_0j7
  · exact n11650_0_0j8
  · exact n11650_0_0j9
  · exact n11650_0_0j10
private theorem n11651_0_0j0 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11651_0_0v (by simp) n11651_0_0t0
private theorem n11651_0_0j1 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11651_0_0v (by simp) n11651_0_0t1
private theorem n11651_0_0j2 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11651_0_0v (by simp) n11651_0_0t2
private theorem n11651_0_0j3 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11651_0_0v (by simp) n11651_0_0t3
private theorem n11651_0_0j5 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11651_0_0v (by simp) n11651_0_0t5
private theorem n11651_0_0j6 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11651_0_0v (fun _ => activeSpan139) n11651_0_0t6
private theorem n11651_0_0j7 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11651_0_0v (by simp) n11651_0_0t7
private theorem n11651_0_0j8 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11651_0_0v (by simp) n11651_0_0t8
private theorem n11651_0_0j9 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11651_0_0v (by simp) n11651_0_0t9
private theorem n11651_0_0j4 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11651_valid endpointValue11652_valid endpointPass11651_4
private theorem n11651_0_0j10 : SpanFeatureComponent (atomOwner ⟨11651,by decide⟩) 139 (⟨3669561,5242880,by decide,by decide⟩ : ℚ) (⟨61924807,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11651_valid endpointValue11652_valid endpointPass11651_10
theorem atomReplay11651 : Numerics.SpanFeatureBounds (atomOwner ⟨11651,by decide⟩) (atomSpan ⟨11651,by decide⟩) (atomLeft ⟨11651,by decide⟩) (atomRight ⟨11651,by decide⟩) := by
  have hs : atomSpan ⟨11651,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11651,by decide⟩ = (⟨3669561,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11651,by decide⟩ = (⟨61924807,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11651_0_0j0
  · exact n11651_0_0j1
  · exact n11651_0_0j2
  · exact n11651_0_0j3
  · exact n11651_0_0j4
  · exact n11651_0_0j5
  · exact n11651_0_0j6
  · exact n11651_0_0j7
  · exact n11651_0_0j8
  · exact n11651_0_0j9
  · exact n11651_0_0j10
private theorem n11652_0_0j0 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11652_0_0v (by simp) n11652_0_0t0
private theorem n11652_0_0j1 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11652_0_0v (by simp) n11652_0_0t1
private theorem n11652_0_0j2 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11652_0_0v (by simp) n11652_0_0t2
private theorem n11652_0_0j3 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11652_0_0v (by simp) n11652_0_0t3
private theorem n11652_0_0j5 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11652_0_0v (by simp) n11652_0_0t5
private theorem n11652_0_0j6 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11652_0_0v (fun _ => activeSpan139) n11652_0_0t6
private theorem n11652_0_0j7 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11652_0_0v (by simp) n11652_0_0t7
private theorem n11652_0_0j8 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11652_0_0v (by simp) n11652_0_0t8
private theorem n11652_0_0j9 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11652_0_0v (by simp) n11652_0_0t9
private theorem n11652_0_0j4 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11652_valid endpointValue11653_valid endpointPass11652_4
private theorem n11652_0_0j10 : SpanFeatureComponent (atomOwner ⟨11652,by decide⟩) 139 (⟨61924807,88473600,by decide,by decide⟩ : ℚ) (⟨99081137,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11652_valid endpointValue11653_valid endpointPass11652_10
theorem atomReplay11652 : Numerics.SpanFeatureBounds (atomOwner ⟨11652,by decide⟩) (atomSpan ⟨11652,by decide⟩) (atomLeft ⟨11652,by decide⟩) (atomRight ⟨11652,by decide⟩) := by
  have hs : atomSpan ⟨11652,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11652,by decide⟩ = (⟨61924807,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11652,by decide⟩ = (⟨99081137,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11652_0_0j0
  · exact n11652_0_0j1
  · exact n11652_0_0j2
  · exact n11652_0_0j3
  · exact n11652_0_0j4
  · exact n11652_0_0j5
  · exact n11652_0_0j6
  · exact n11652_0_0j7
  · exact n11652_0_0j8
  · exact n11652_0_0j9
  · exact n11652_0_0j10
private theorem n11653_0_0j0 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11653_0_0v (by simp) n11653_0_0t0
private theorem n11653_0_0j1 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11653_0_0v (by simp) n11653_0_0t1
private theorem n11653_0_0j2 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11653_0_0v (by simp) n11653_0_0t2
private theorem n11653_0_0j3 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11653_0_0v (by simp) n11653_0_0t3
private theorem n11653_0_0j5 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11653_0_0v (by simp) n11653_0_0t5
private theorem n11653_0_0j6 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11653_0_0v (fun _ => activeSpan139) n11653_0_0t6
private theorem n11653_0_0j7 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11653_0_0v (by simp) n11653_0_0t7
private theorem n11653_0_0j8 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11653_0_0v (by simp) n11653_0_0t8
private theorem n11653_0_0j9 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11653_0_0v (by simp) n11653_0_0t9
private theorem n11653_0_0j4 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11653_valid endpointValue11654_valid endpointPass11653_4
private theorem n11653_0_0j10 : SpanFeatureComponent (atomOwner ⟨11653,by decide⟩) 139 (⟨99081137,141557760,by decide,by decide⟩ : ℚ) (⟨286697,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11653_valid endpointValue11654_valid endpointPass11653_10
theorem atomReplay11653 : Numerics.SpanFeatureBounds (atomOwner ⟨11653,by decide⟩) (atomSpan ⟨11653,by decide⟩) (atomLeft ⟨11653,by decide⟩) (atomRight ⟨11653,by decide⟩) := by
  have hs : atomSpan ⟨11653,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11653,by decide⟩ = (⟨99081137,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11653,by decide⟩ = (⟨286697,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11653_0_0j0
  · exact n11653_0_0j1
  · exact n11653_0_0j2
  · exact n11653_0_0j3
  · exact n11653_0_0j4
  · exact n11653_0_0j5
  · exact n11653_0_0j6
  · exact n11653_0_0j7
  · exact n11653_0_0j8
  · exact n11653_0_0j9
  · exact n11653_0_0j10
private theorem n11654_0_0j0 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11654_0_0v (by simp) n11654_0_0t0
private theorem n11654_0_0j1 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11654_0_0v (by simp) n11654_0_0t1
private theorem n11654_0_0j2 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11654_0_0v (by simp) n11654_0_0t2
private theorem n11654_0_0j3 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11654_0_0v (by simp) n11654_0_0t3
private theorem n11654_0_0j5 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11654_0_0v (by simp) n11654_0_0t5
private theorem n11654_0_0j6 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11654_0_0v (fun _ => activeSpan139) n11654_0_0t6
private theorem n11654_0_0j7 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11654_0_0v (by simp) n11654_0_0t7
private theorem n11654_0_0j8 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11654_0_0v (by simp) n11654_0_0t8
private theorem n11654_0_0j9 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11654_0_0v (by simp) n11654_0_0t9
private theorem n11654_0_0j4 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11654_valid endpointValue11655_valid endpointPass11654_4
private theorem n11654_0_0j10 : SpanFeatureComponent (atomOwner ⟨11654,by decide⟩) 139 (⟨286697,409600,by decide,by decide⟩ : ℚ) (⟨495418643,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11654_valid endpointValue11655_valid endpointPass11654_10
theorem atomReplay11654 : Numerics.SpanFeatureBounds (atomOwner ⟨11654,by decide⟩) (atomSpan ⟨11654,by decide⟩) (atomLeft ⟨11654,by decide⟩) (atomRight ⟨11654,by decide⟩) := by
  have hs : atomSpan ⟨11654,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11654,by decide⟩ = (⟨286697,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11654,by decide⟩ = (⟨495418643,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11654_0_0j0
  · exact n11654_0_0j1
  · exact n11654_0_0j2
  · exact n11654_0_0j3
  · exact n11654_0_0j4
  · exact n11654_0_0j5
  · exact n11654_0_0j6
  · exact n11654_0_0j7
  · exact n11654_0_0j8
  · exact n11654_0_0j9
  · exact n11654_0_0j10
private theorem n11655_0_0j0 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11655_0_0v (by simp) n11655_0_0t0
private theorem n11655_0_0j1 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11655_0_0v (by simp) n11655_0_0t1
private theorem n11655_0_0j2 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11655_0_0v (by simp) n11655_0_0t2
private theorem n11655_0_0j3 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11655_0_0v (by simp) n11655_0_0t3
private theorem n11655_0_0j5 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11655_0_0v (by simp) n11655_0_0t5
private theorem n11655_0_0j6 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11655_0_0v (fun _ => activeSpan139) n11655_0_0t6
private theorem n11655_0_0j7 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11655_0_0v (by simp) n11655_0_0t7
private theorem n11655_0_0j8 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11655_0_0v (by simp) n11655_0_0t8
private theorem n11655_0_0j9 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11655_0_0v (by simp) n11655_0_0t9
private theorem n11655_0_0j4 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11655_valid endpointValue11656_valid endpointPass11655_4
private theorem n11655_0_0j10 : SpanFeatureComponent (atomOwner ⟨11655,by decide⟩) 139 (⟨495418643,707788800,by decide,by decide⟩ : ℚ) (⟨12385609,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11655_valid endpointValue11656_valid endpointPass11655_10
theorem atomReplay11655 : Numerics.SpanFeatureBounds (atomOwner ⟨11655,by decide⟩) (atomSpan ⟨11655,by decide⟩) (atomLeft ⟨11655,by decide⟩) (atomRight ⟨11655,by decide⟩) := by
  have hs : atomSpan ⟨11655,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11655,by decide⟩ = (⟨495418643,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11655,by decide⟩ = (⟨12385609,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11655_0_0j0
  · exact n11655_0_0j1
  · exact n11655_0_0j2
  · exact n11655_0_0j3
  · exact n11655_0_0j4
  · exact n11655_0_0j5
  · exact n11655_0_0j6
  · exact n11655_0_0j7
  · exact n11655_0_0j8
  · exact n11655_0_0j9
  · exact n11655_0_0j10
private theorem n11656_0_0j0 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11656_0_0v (by simp) n11656_0_0t0
private theorem n11656_0_0j1 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11656_0_0v (by simp) n11656_0_0t1
private theorem n11656_0_0j2 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11656_0_0v (by simp) n11656_0_0t2
private theorem n11656_0_0j3 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11656_0_0v (by simp) n11656_0_0t3
private theorem n11656_0_0j5 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11656_0_0v (by simp) n11656_0_0t5
private theorem n11656_0_0j6 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11656_0_0v (fun _ => activeSpan139) n11656_0_0t6
private theorem n11656_0_0j7 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11656_0_0v (by simp) n11656_0_0t7
private theorem n11656_0_0j8 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11656_0_0v (by simp) n11656_0_0t8
private theorem n11656_0_0j9 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11656_0_0v (by simp) n11656_0_0t9
private theorem n11656_0_0j4 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11656_valid endpointValue11657_valid endpointPass11656_4
private theorem n11656_0_0j10 : SpanFeatureComponent (atomOwner ⟨11656,by decide⟩) 139 (⟨12385609,17694720,by decide,by decide⟩ : ℚ) (⟨18349243,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11656_valid endpointValue11657_valid endpointPass11656_10
theorem atomReplay11656 : Numerics.SpanFeatureBounds (atomOwner ⟨11656,by decide⟩) (atomSpan ⟨11656,by decide⟩) (atomLeft ⟨11656,by decide⟩) (atomRight ⟨11656,by decide⟩) := by
  have hs : atomSpan ⟨11656,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11656,by decide⟩ = (⟨12385609,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11656,by decide⟩ = (⟨18349243,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11656_0_0j0
  · exact n11656_0_0j1
  · exact n11656_0_0j2
  · exact n11656_0_0j3
  · exact n11656_0_0j4
  · exact n11656_0_0j5
  · exact n11656_0_0j6
  · exact n11656_0_0j7
  · exact n11656_0_0j8
  · exact n11656_0_0j9
  · exact n11656_0_0j10
private theorem n11657_0_0j0 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11657_0_0v (by simp) n11657_0_0t0
private theorem n11657_0_0j1 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11657_0_0v (by simp) n11657_0_0t1
private theorem n11657_0_0j2 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11657_0_0v (by simp) n11657_0_0t2
private theorem n11657_0_0j3 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11657_0_0v (by simp) n11657_0_0t3
private theorem n11657_0_0j5 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11657_0_0v (by simp) n11657_0_0t5
private theorem n11657_0_0j6 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11657_0_0v (fun _ => activeSpan139) n11657_0_0t6
private theorem n11657_0_0j7 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11657_0_0v (by simp) n11657_0_0t7
private theorem n11657_0_0j8 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11657_0_0v (by simp) n11657_0_0t8
private theorem n11657_0_0j9 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11657_0_0v (by simp) n11657_0_0t9
private theorem n11657_0_0j4 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11657_valid endpointValue11658_valid endpointPass11657_4
private theorem n11657_0_0j10 : SpanFeatureComponent (atomOwner ⟨11657,by decide⟩) 139 (⟨18349243,26214400,by decide,by decide⟩ : ℚ) (⟨193529,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11657_valid endpointValue11658_valid endpointPass11657_10
theorem atomReplay11657 : Numerics.SpanFeatureBounds (atomOwner ⟨11657,by decide⟩) (atomSpan ⟨11657,by decide⟩) (atomLeft ⟨11657,by decide⟩) (atomRight ⟨11657,by decide⟩) := by
  have hs : atomSpan ⟨11657,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11657,by decide⟩ = (⟨18349243,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11657,by decide⟩ = (⟨193529,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11657_0_0j0
  · exact n11657_0_0j1
  · exact n11657_0_0j2
  · exact n11657_0_0j3
  · exact n11657_0_0j4
  · exact n11657_0_0j5
  · exact n11657_0_0j6
  · exact n11657_0_0j7
  · exact n11657_0_0j8
  · exact n11657_0_0j9
  · exact n11657_0_0j10
private theorem n11658_0_0j0 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11658_0_0v (by simp) n11658_0_0t0
private theorem n11658_0_0j1 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11658_0_0v (by simp) n11658_0_0t1
private theorem n11658_0_0j2 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11658_0_0v (by simp) n11658_0_0t2
private theorem n11658_0_0j3 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11658_0_0v (by simp) n11658_0_0t3
private theorem n11658_0_0j5 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11658_0_0v (by simp) n11658_0_0t5
private theorem n11658_0_0j6 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11658_0_0v (fun _ => activeSpan139) n11658_0_0t6
private theorem n11658_0_0j7 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11658_0_0v (by simp) n11658_0_0t7
private theorem n11658_0_0j8 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11658_0_0v (by simp) n11658_0_0t8
private theorem n11658_0_0j9 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11658_0_0v (by simp) n11658_0_0t9
private theorem n11658_0_0j4 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11658_valid endpointValue11659_valid endpointPass11658_4
private theorem n11658_0_0j10 : SpanFeatureComponent (atomOwner ⟨11658,by decide⟩) 139 (⟨193529,276480,by decide,by decide⟩ : ℚ) (⟨495438391,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11658_valid endpointValue11659_valid endpointPass11658_10
theorem atomReplay11658 : Numerics.SpanFeatureBounds (atomOwner ⟨11658,by decide⟩) (atomSpan ⟨11658,by decide⟩) (atomLeft ⟨11658,by decide⟩) (atomRight ⟨11658,by decide⟩) := by
  have hs : atomSpan ⟨11658,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11658,by decide⟩ = (⟨193529,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11658,by decide⟩ = (⟨495438391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11658_0_0j0
  · exact n11658_0_0j1
  · exact n11658_0_0j2
  · exact n11658_0_0j3
  · exact n11658_0_0j4
  · exact n11658_0_0j5
  · exact n11658_0_0j6
  · exact n11658_0_0j7
  · exact n11658_0_0j8
  · exact n11658_0_0j9
  · exact n11658_0_0j10
private theorem n11659_0_0j0 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11659_0_0v (by simp) n11659_0_0t0
private theorem n11659_0_0j1 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11659_0_0v (by simp) n11659_0_0t1
private theorem n11659_0_0j2 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11659_0_0v (by simp) n11659_0_0t2
private theorem n11659_0_0j3 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11659_0_0v (by simp) n11659_0_0t3
private theorem n11659_0_0j5 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11659_0_0v (by simp) n11659_0_0t5
private theorem n11659_0_0j6 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11659_0_0v (fun _ => activeSpan139) n11659_0_0t6
private theorem n11659_0_0j7 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11659_0_0v (by simp) n11659_0_0t7
private theorem n11659_0_0j8 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11659_0_0v (by simp) n11659_0_0t8
private theorem n11659_0_0j9 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11659_0_0v (by simp) n11659_0_0t9
private theorem n11659_0_0j4 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11659_valid endpointValue11660_valid endpointPass11659_4
private theorem n11659_0_0j10 : SpanFeatureComponent (atomOwner ⟨11659,by decide⟩) 139 (⟨495438391,707788800,by decide,by decide⟩ : ℚ) (⟨2293713,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11659_valid endpointValue11660_valid endpointPass11659_10
theorem atomReplay11659 : Numerics.SpanFeatureBounds (atomOwner ⟨11659,by decide⟩) (atomSpan ⟨11659,by decide⟩) (atomLeft ⟨11659,by decide⟩) (atomRight ⟨11659,by decide⟩) := by
  have hs : atomSpan ⟨11659,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11659,by decide⟩ = (⟨495438391,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11659,by decide⟩ = (⟨2293713,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11659_0_0j0
  · exact n11659_0_0j1
  · exact n11659_0_0j2
  · exact n11659_0_0j3
  · exact n11659_0_0j4
  · exact n11659_0_0j5
  · exact n11659_0_0j6
  · exact n11659_0_0j7
  · exact n11659_0_0j8
  · exact n11659_0_0j9
  · exact n11659_0_0j10
private theorem n11660_0_0j0 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11660_0_0v (by simp) n11660_0_0t0
private theorem n11660_0_0j1 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11660_0_0v (by simp) n11660_0_0t1
private theorem n11660_0_0j2 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11660_0_0v (by simp) n11660_0_0t2
private theorem n11660_0_0j3 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11660_0_0v (by simp) n11660_0_0t3
private theorem n11660_0_0j5 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11660_0_0v (by simp) n11660_0_0t5
private theorem n11660_0_0j6 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11660_0_0v (fun _ => activeSpan139) n11660_0_0t6
private theorem n11660_0_0j7 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11660_0_0v (by simp) n11660_0_0t7
private theorem n11660_0_0j8 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11660_0_0v (by simp) n11660_0_0t8
private theorem n11660_0_0j9 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11660_0_0v (by simp) n11660_0_0t9
private theorem n11660_0_0j4 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11660_valid endpointValue11661_valid endpointPass11660_4
private theorem n11660_0_0j10 : SpanFeatureComponent (atomOwner ⟨11660,by decide⟩) 139 (⟨2293713,3276800,by decide,by decide⟩ : ℚ) (⟨7741369,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11660_valid endpointValue11661_valid endpointPass11660_10
theorem atomReplay11660 : Numerics.SpanFeatureBounds (atomOwner ⟨11660,by decide⟩) (atomSpan ⟨11660,by decide⟩) (atomLeft ⟨11660,by decide⟩) (atomRight ⟨11660,by decide⟩) := by
  have hs : atomSpan ⟨11660,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11660,by decide⟩ = (⟨2293713,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11660,by decide⟩ = (⟨7741369,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11660_0_0j0
  · exact n11660_0_0j1
  · exact n11660_0_0j2
  · exact n11660_0_0j3
  · exact n11660_0_0j4
  · exact n11660_0_0j5
  · exact n11660_0_0j6
  · exact n11660_0_0j7
  · exact n11660_0_0j8
  · exact n11660_0_0j9
  · exact n11660_0_0j10
private theorem n11661_0_0j0 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11661_0_0v (by simp) n11661_0_0t0
private theorem n11661_0_0j1 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11661_0_0v (by simp) n11661_0_0t1
private theorem n11661_0_0j2 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11661_0_0v (by simp) n11661_0_0t2
private theorem n11661_0_0j3 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11661_0_0v (by simp) n11661_0_0t3
private theorem n11661_0_0j5 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11661_0_0v (by simp) n11661_0_0t5
private theorem n11661_0_0j6 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11661_0_0v (fun _ => activeSpan139) n11661_0_0t6
private theorem n11661_0_0j7 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11661_0_0v (by simp) n11661_0_0t7
private theorem n11661_0_0j8 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11661_0_0v (by simp) n11661_0_0t8
private theorem n11661_0_0j9 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11661_0_0v (by simp) n11661_0_0t9
private theorem n11661_0_0j4 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11661_valid endpointValue11662_valid endpointPass11661_4
private theorem n11661_0_0j10 : SpanFeatureComponent (atomOwner ⟨11661,by decide⟩) 139 (⟨7741369,11059200,by decide,by decide⟩ : ℚ) (⟨7,10,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11661_valid endpointValue11662_valid endpointPass11661_10
theorem atomReplay11661 : Numerics.SpanFeatureBounds (atomOwner ⟨11661,by decide⟩) (atomSpan ⟨11661,by decide⟩) (atomLeft ⟨11661,by decide⟩) (atomRight ⟨11661,by decide⟩) := by
  have hs : atomSpan ⟨11661,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11661,by decide⟩ = (⟨7741369,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11661,by decide⟩ = (⟨7,10,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11661_0_0j0
  · exact n11661_0_0j1
  · exact n11661_0_0j2
  · exact n11661_0_0j3
  · exact n11661_0_0j4
  · exact n11661_0_0j5
  · exact n11661_0_0j6
  · exact n11661_0_0j7
  · exact n11661_0_0j8
  · exact n11661_0_0j9
  · exact n11661_0_0j10
private theorem n11662_0_0j0 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11662_0_0v (by simp) n11662_0_0t0
private theorem n11662_0_0j1 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11662_0_0v (by simp) n11662_0_0t1
private theorem n11662_0_0j2 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11662_0_0v (by simp) n11662_0_0t2
private theorem n11662_0_0j3 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11662_0_0v (by simp) n11662_0_0t3
private theorem n11662_0_0j5 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11662_0_0v (by simp) n11662_0_0t5
private theorem n11662_0_0j6 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11662_0_0v (fun _ => activeSpan140) n11662_0_0t6
private theorem n11662_0_0j7 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11662_0_0v (by simp) n11662_0_0t7
private theorem n11662_0_0j8 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11662_0_0v (by simp) n11662_0_0t8
private theorem n11662_0_0j9 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11662_0_0v (by simp) n11662_0_0t9
private theorem n11662_0_0j4 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11662_valid endpointValue11663_valid endpointPass11662_4
private theorem n11662_0_0j10 : SpanFeatureComponent (atomOwner ⟨11662,by decide⟩) 140 (⟨7,10,by decide,by decide⟩ : ℚ) (⟨7741511,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11662_valid endpointValue11663_valid endpointPass11662_10
theorem atomReplay11662 : Numerics.SpanFeatureBounds (atomOwner ⟨11662,by decide⟩) (atomSpan ⟨11662,by decide⟩) (atomLeft ⟨11662,by decide⟩) (atomRight ⟨11662,by decide⟩) := by
  have hs : atomSpan ⟨11662,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11662,by decide⟩ = (⟨7,10,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11662,by decide⟩ = (⟨7741511,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11662_0_0j0
  · exact n11662_0_0j1
  · exact n11662_0_0j2
  · exact n11662_0_0j3
  · exact n11662_0_0j4
  · exact n11662_0_0j5
  · exact n11662_0_0j6
  · exact n11662_0_0j7
  · exact n11662_0_0j8
  · exact n11662_0_0j9
  · exact n11662_0_0j10
private theorem n11663_0_0j0 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11663_0_0v (by simp) n11663_0_0t0
private theorem n11663_0_0j1 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11663_0_0v (by simp) n11663_0_0t1
private theorem n11663_0_0j2 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11663_0_0v (by simp) n11663_0_0t2
private theorem n11663_0_0j3 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11663_0_0v (by simp) n11663_0_0t3
private theorem n11663_0_0j5 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11663_0_0v (by simp) n11663_0_0t5
private theorem n11663_0_0j6 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11663_0_0v (fun _ => activeSpan140) n11663_0_0t6
private theorem n11663_0_0j7 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11663_0_0v (by simp) n11663_0_0t7
private theorem n11663_0_0j8 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11663_0_0v (by simp) n11663_0_0t8
private theorem n11663_0_0j9 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11663_0_0v (by simp) n11663_0_0t9
private theorem n11663_0_0j4 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11663_valid endpointValue11664_valid endpointPass11663_4
private theorem n11663_0_0j10 : SpanFeatureComponent (atomOwner ⟨11663,by decide⟩) 140 (⟨7741511,11059200,by decide,by decide⟩ : ℚ) (⟨2293807,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11663_valid endpointValue11664_valid endpointPass11663_10
theorem atomReplay11663 : Numerics.SpanFeatureBounds (atomOwner ⟨11663,by decide⟩) (atomSpan ⟨11663,by decide⟩) (atomLeft ⟨11663,by decide⟩) (atomRight ⟨11663,by decide⟩) := by
  have hs : atomSpan ⟨11663,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11663,by decide⟩ = (⟨7741511,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11663,by decide⟩ = (⟨2293807,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11663_0_0j0
  · exact n11663_0_0j1
  · exact n11663_0_0j2
  · exact n11663_0_0j3
  · exact n11663_0_0j4
  · exact n11663_0_0j5
  · exact n11663_0_0j6
  · exact n11663_0_0j7
  · exact n11663_0_0j8
  · exact n11663_0_0j9
  · exact n11663_0_0j10
private theorem n11664_0_0j0 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11664_0_0v (by simp) n11664_0_0t0
private theorem n11664_0_0j1 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11664_0_0v (by simp) n11664_0_0t1
private theorem n11664_0_0j2 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11664_0_0v (by simp) n11664_0_0t2
private theorem n11664_0_0j3 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11664_0_0v (by simp) n11664_0_0t3
private theorem n11664_0_0j5 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11664_0_0v (by simp) n11664_0_0t5
private theorem n11664_0_0j6 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11664_0_0v (fun _ => activeSpan140) n11664_0_0t6
private theorem n11664_0_0j7 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11664_0_0v (by simp) n11664_0_0t7
private theorem n11664_0_0j8 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11664_0_0v (by simp) n11664_0_0t8
private theorem n11664_0_0j9 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11664_0_0v (by simp) n11664_0_0t9
private theorem n11664_0_0j4 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11664_valid endpointValue11665_valid endpointPass11664_4
private theorem n11664_0_0j10 : SpanFeatureComponent (atomOwner ⟨11664,by decide⟩) 140 (⟨2293807,3276800,by decide,by decide⟩ : ℚ) (⟨193543,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11664_valid endpointValue11665_valid endpointPass11664_10
theorem atomReplay11664 : Numerics.SpanFeatureBounds (atomOwner ⟨11664,by decide⟩) (atomSpan ⟨11664,by decide⟩) (atomLeft ⟨11664,by decide⟩) (atomRight ⟨11664,by decide⟩) := by
  have hs : atomSpan ⟨11664,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11664,by decide⟩ = (⟨2293807,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11664,by decide⟩ = (⟨193543,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11664_0_0j0
  · exact n11664_0_0j1
  · exact n11664_0_0j2
  · exact n11664_0_0j3
  · exact n11664_0_0j4
  · exact n11664_0_0j5
  · exact n11664_0_0j6
  · exact n11664_0_0j7
  · exact n11664_0_0j8
  · exact n11664_0_0j9
  · exact n11664_0_0j10
private theorem n11665_0_0j0 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11665_0_0v (by simp) n11665_0_0t0
private theorem n11665_0_0j1 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11665_0_0v (by simp) n11665_0_0t1
private theorem n11665_0_0j2 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11665_0_0v (by simp) n11665_0_0t2
private theorem n11665_0_0j3 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11665_0_0v (by simp) n11665_0_0t3
private theorem n11665_0_0j5 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11665_0_0v (by simp) n11665_0_0t5
private theorem n11665_0_0j6 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11665_0_0v (fun _ => activeSpan140) n11665_0_0t6
private theorem n11665_0_0j7 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11665_0_0v (by simp) n11665_0_0t7
private theorem n11665_0_0j8 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11665_0_0v (by simp) n11665_0_0t8
private theorem n11665_0_0j9 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11665_0_0v (by simp) n11665_0_0t9
private theorem n11665_0_0j4 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11665_valid endpointValue11666_valid endpointPass11665_4
private theorem n11665_0_0j10 : SpanFeatureComponent (atomOwner ⟨11665,by decide⟩) 140 (⟨193543,276480,by decide,by decide⟩ : ℚ) (⟨18350917,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11665_valid endpointValue11666_valid endpointPass11665_10
theorem atomReplay11665 : Numerics.SpanFeatureBounds (atomOwner ⟨11665,by decide⟩) (atomSpan ⟨11665,by decide⟩) (atomLeft ⟨11665,by decide⟩) (atomRight ⟨11665,by decide⟩) := by
  have hs : atomSpan ⟨11665,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11665,by decide⟩ = (⟨193543,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11665,by decide⟩ = (⟨18350917,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11665_0_0j0
  · exact n11665_0_0j1
  · exact n11665_0_0j2
  · exact n11665_0_0j3
  · exact n11665_0_0j4
  · exact n11665_0_0j5
  · exact n11665_0_0j6
  · exact n11665_0_0j7
  · exact n11665_0_0j8
  · exact n11665_0_0j9
  · exact n11665_0_0j10
private theorem n11666_0_0j0 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11666_0_0v (by simp) n11666_0_0t0
private theorem n11666_0_0j1 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11666_0_0v (by simp) n11666_0_0t1
private theorem n11666_0_0j2 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11666_0_0v (by simp) n11666_0_0t2
private theorem n11666_0_0j3 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11666_0_0v (by simp) n11666_0_0t3
private theorem n11666_0_0j5 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11666_0_0v (by simp) n11666_0_0t5
private theorem n11666_0_0j6 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11666_0_0v (fun _ => activeSpan140) n11666_0_0t6
private theorem n11666_0_0j7 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11666_0_0v (by simp) n11666_0_0t7
private theorem n11666_0_0j8 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11666_0_0v (by simp) n11666_0_0t8
private theorem n11666_0_0j9 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11666_0_0v (by simp) n11666_0_0t9
private theorem n11666_0_0j4 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11666_valid endpointValue11667_valid endpointPass11666_4
private theorem n11666_0_0j10 : SpanFeatureComponent (atomOwner ⟨11666,by decide⟩) 140 (⟨18350917,26214400,by decide,by decide⟩ : ℚ) (⟨12386999,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11666_valid endpointValue11667_valid endpointPass11666_10
theorem atomReplay11666 : Numerics.SpanFeatureBounds (atomOwner ⟨11666,by decide⟩) (atomSpan ⟨11666,by decide⟩) (atomLeft ⟨11666,by decide⟩) (atomRight ⟨11666,by decide⟩) := by
  have hs : atomSpan ⟨11666,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11666,by decide⟩ = (⟨18350917,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11666,by decide⟩ = (⟨12386999,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11666_0_0j0
  · exact n11666_0_0j1
  · exact n11666_0_0j2
  · exact n11666_0_0j3
  · exact n11666_0_0j4
  · exact n11666_0_0j5
  · exact n11666_0_0j6
  · exact n11666_0_0j7
  · exact n11666_0_0j8
  · exact n11666_0_0j9
  · exact n11666_0_0j10
private theorem n11667_0_0j0 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11667_0_0v (by simp) n11667_0_0t0
private theorem n11667_0_0j1 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11667_0_0v (by simp) n11667_0_0t1
private theorem n11667_0_0j2 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11667_0_0v (by simp) n11667_0_0t2
private theorem n11667_0_0j3 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11667_0_0v (by simp) n11667_0_0t3
private theorem n11667_0_0j5 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11667_0_0v (by simp) n11667_0_0t5
private theorem n11667_0_0j6 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11667_0_0v (fun _ => activeSpan140) n11667_0_0t6
private theorem n11667_0_0j7 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11667_0_0v (by simp) n11667_0_0t7
private theorem n11667_0_0j8 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11667_0_0v (by simp) n11667_0_0t8
private theorem n11667_0_0j9 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11667_0_0v (by simp) n11667_0_0t9
private theorem n11667_0_0j4 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11667_valid endpointValue11668_valid endpointPass11667_4
private theorem n11667_0_0j10 : SpanFeatureComponent (atomOwner ⟨11667,by decide⟩) 140 (⟨12386999,17694720,by decide,by decide⟩ : ℚ) (⟨495485677,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11667_valid endpointValue11668_valid endpointPass11667_10
theorem atomReplay11667 : Numerics.SpanFeatureBounds (atomOwner ⟨11667,by decide⟩) (atomSpan ⟨11667,by decide⟩) (atomLeft ⟨11667,by decide⟩) (atomRight ⟨11667,by decide⟩) := by
  have hs : atomSpan ⟨11667,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11667,by decide⟩ = (⟨12386999,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11667,by decide⟩ = (⟨495485677,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11667_0_0j0
  · exact n11667_0_0j1
  · exact n11667_0_0j2
  · exact n11667_0_0j3
  · exact n11667_0_0j4
  · exact n11667_0_0j5
  · exact n11667_0_0j6
  · exact n11667_0_0j7
  · exact n11667_0_0j8
  · exact n11667_0_0j9
  · exact n11667_0_0j10
private theorem n11668_0_0j0 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11668_0_0v (by simp) n11668_0_0t0
private theorem n11668_0_0j1 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11668_0_0v (by simp) n11668_0_0t1
private theorem n11668_0_0j2 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11668_0_0v (by simp) n11668_0_0t2
private theorem n11668_0_0j3 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11668_0_0v (by simp) n11668_0_0t3
private theorem n11668_0_0j5 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11668_0_0v (by simp) n11668_0_0t5
private theorem n11668_0_0j6 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11668_0_0v (fun _ => activeSpan140) n11668_0_0t6
private theorem n11668_0_0j7 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11668_0_0v (by simp) n11668_0_0t7
private theorem n11668_0_0j8 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11668_0_0v (by simp) n11668_0_0t8
private theorem n11668_0_0j9 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11668_0_0v (by simp) n11668_0_0t9
private theorem n11668_0_0j4 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11668_valid endpointValue11669_valid endpointPass11668_4
private theorem n11668_0_0j10 : SpanFeatureComponent (atomOwner ⟨11668,by decide⟩) 140 (⟨495485677,707788800,by decide,by decide⟩ : ℚ) (⟨286743,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11668_valid endpointValue11669_valid endpointPass11668_10
theorem atomReplay11668 : Numerics.SpanFeatureBounds (atomOwner ⟨11668,by decide⟩) (atomSpan ⟨11668,by decide⟩) (atomLeft ⟨11668,by decide⟩) (atomRight ⟨11668,by decide⟩) := by
  have hs : atomSpan ⟨11668,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11668,by decide⟩ = (⟨495485677,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11668,by decide⟩ = (⟨286743,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11668_0_0j0
  · exact n11668_0_0j1
  · exact n11668_0_0j2
  · exact n11668_0_0j3
  · exact n11668_0_0j4
  · exact n11668_0_0j5
  · exact n11668_0_0j6
  · exact n11668_0_0j7
  · exact n11668_0_0j8
  · exact n11668_0_0j9
  · exact n11668_0_0j10
private theorem n11669_0_0j0 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11669_0_0v (by simp) n11669_0_0t0
private theorem n11669_0_0j1 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11669_0_0v (by simp) n11669_0_0t1
private theorem n11669_0_0j2 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11669_0_0v (by simp) n11669_0_0t2
private theorem n11669_0_0j3 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11669_0_0v (by simp) n11669_0_0t3
private theorem n11669_0_0j5 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11669_0_0v (by simp) n11669_0_0t5
private theorem n11669_0_0j6 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11669_0_0v (fun _ => activeSpan140) n11669_0_0t6
private theorem n11669_0_0j7 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11669_0_0v (by simp) n11669_0_0t7
private theorem n11669_0_0j8 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11669_0_0v (by simp) n11669_0_0t8
private theorem n11669_0_0j9 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11669_0_0v (by simp) n11669_0_0t9
private theorem n11669_0_0j4 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11669_valid endpointValue11670_valid endpointPass11669_4
private theorem n11669_0_0j10 : SpanFeatureComponent (atomOwner ⟨11669,by decide⟩) 140 (⟨286743,409600,by decide,by decide⟩ : ℚ) (⟨99099727,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11669_valid endpointValue11670_valid endpointPass11669_10
theorem atomReplay11669 : Numerics.SpanFeatureBounds (atomOwner ⟨11669,by decide⟩) (atomSpan ⟨11669,by decide⟩) (atomLeft ⟨11669,by decide⟩) (atomRight ⟨11669,by decide⟩) := by
  have hs : atomSpan ⟨11669,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11669,by decide⟩ = (⟨286743,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11669,by decide⟩ = (⟨99099727,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11669_0_0j0
  · exact n11669_0_0j1
  · exact n11669_0_0j2
  · exact n11669_0_0j3
  · exact n11669_0_0j4
  · exact n11669_0_0j5
  · exact n11669_0_0j6
  · exact n11669_0_0j7
  · exact n11669_0_0j8
  · exact n11669_0_0j9
  · exact n11669_0_0j10
private theorem n11670_0_0j0 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11670_0_0v (by simp) n11670_0_0t0
private theorem n11670_0_0j1 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11670_0_0v (by simp) n11670_0_0t1
private theorem n11670_0_0j2 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11670_0_0v (by simp) n11670_0_0t2
private theorem n11670_0_0j3 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11670_0_0v (by simp) n11670_0_0t3
private theorem n11670_0_0j5 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11670_0_0v (by simp) n11670_0_0t5
private theorem n11670_0_0j6 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11670_0_0v (fun _ => activeSpan140) n11670_0_0t6
private theorem n11670_0_0j7 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11670_0_0v (by simp) n11670_0_0t7
private theorem n11670_0_0j8 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11670_0_0v (by simp) n11670_0_0t8
private theorem n11670_0_0j9 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11670_0_0v (by simp) n11670_0_0t9
private theorem n11670_0_0j4 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11670_valid endpointValue11671_valid endpointPass11670_4
private theorem n11670_0_0j10 : SpanFeatureComponent (atomOwner ⟨11670,by decide⟩) 140 (⟨99099727,141557760,by decide,by decide⟩ : ℚ) (⟨61938233,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11670_valid endpointValue11671_valid endpointPass11670_10
theorem atomReplay11670 : Numerics.SpanFeatureBounds (atomOwner ⟨11670,by decide⟩) (atomSpan ⟨11670,by decide⟩) (atomLeft ⟨11670,by decide⟩) (atomRight ⟨11670,by decide⟩) := by
  have hs : atomSpan ⟨11670,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11670,by decide⟩ = (⟨99099727,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11670,by decide⟩ = (⟨61938233,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11670_0_0j0
  · exact n11670_0_0j1
  · exact n11670_0_0j2
  · exact n11670_0_0j3
  · exact n11670_0_0j4
  · exact n11670_0_0j5
  · exact n11670_0_0j6
  · exact n11670_0_0j7
  · exact n11670_0_0j8
  · exact n11670_0_0j9
  · exact n11670_0_0j10
private theorem n11671_0_0j0 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11671_0_0v (by simp) n11671_0_0t0
private theorem n11671_0_0j1 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11671_0_0v (by simp) n11671_0_0t1
private theorem n11671_0_0j2 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11671_0_0v (by simp) n11671_0_0t2
private theorem n11671_0_0j3 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11671_0_0v (by simp) n11671_0_0t3
private theorem n11671_0_0j5 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11671_0_0v (by simp) n11671_0_0t5
private theorem n11671_0_0j6 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11671_0_0v (fun _ => activeSpan140) n11671_0_0t6
private theorem n11671_0_0j7 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11671_0_0v (by simp) n11671_0_0t7
private theorem n11671_0_0j8 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11671_0_0v (by simp) n11671_0_0t8
private theorem n11671_0_0j9 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11671_0_0v (by simp) n11671_0_0t9
private theorem n11671_0_0j4 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11671_valid endpointValue11672_valid endpointPass11671_4
private theorem n11671_0_0j10 : SpanFeatureComponent (atomOwner ⟨11671,by decide⟩) 140 (⟨61938233,88473600,by decide,by decide⟩ : ℚ) (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11671_valid endpointValue11672_valid endpointPass11671_10
theorem atomReplay11671 : Numerics.SpanFeatureBounds (atomOwner ⟨11671,by decide⟩) (atomSpan ⟨11671,by decide⟩) (atomLeft ⟨11671,by decide⟩) (atomRight ⟨11671,by decide⟩) := by
  have hs : atomSpan ⟨11671,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11671,by decide⟩ = (⟨61938233,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11671,by decide⟩ = (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11671_0_0j0
  · exact n11671_0_0j1
  · exact n11671_0_0j2
  · exact n11671_0_0j3
  · exact n11671_0_0j4
  · exact n11671_0_0j5
  · exact n11671_0_0j6
  · exact n11671_0_0j7
  · exact n11671_0_0j8
  · exact n11671_0_0j9
  · exact n11671_0_0j10
private theorem n11672_0_0j0 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11672_0_0v (by simp) n11672_0_0t0
private theorem n11672_0_0j1 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11672_0_0v (by simp) n11672_0_0t1
private theorem n11672_0_0j2 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11672_0_0v (by simp) n11672_0_0t2
private theorem n11672_0_0j3 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11672_0_0v (by simp) n11672_0_0t3
private theorem n11672_0_0j5 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11672_0_0v (by simp) n11672_0_0t5
private theorem n11672_0_0j6 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11672_0_0v (fun _ => activeSpan140) n11672_0_0t6
private theorem n11672_0_0j7 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11672_0_0v (by simp) n11672_0_0t7
private theorem n11672_0_0j8 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11672_0_0v (by simp) n11672_0_0t8
private theorem n11672_0_0j9 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11672_0_0v (by simp) n11672_0_0t9
private theorem n11672_0_0j4 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11672_valid endpointValue11673_valid endpointPass11672_4
private theorem n11672_0_0j10 : SpanFeatureComponent (atomOwner ⟨11672,by decide⟩) 140 (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) (⟨3670471,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11672_valid endpointValue11673_valid endpointPass11672_10
theorem atomReplay11672 : Numerics.SpanFeatureBounds (atomOwner ⟨11672,by decide⟩) (atomSpan ⟨11672,by decide⟩) (atomLeft ⟨11672,by decide⟩) (atomRight ⟨11672,by decide⟩) := by
  have hs : atomSpan ⟨11672,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11672,by decide⟩ = (⟨3964077307,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11672,by decide⟩ = (⟨3670471,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11672_0_0j0
  · exact n11672_0_0j1
  · exact n11672_0_0j2
  · exact n11672_0_0j3
  · exact n11672_0_0j4
  · exact n11672_0_0j5
  · exact n11672_0_0j6
  · exact n11672_0_0j7
  · exact n11672_0_0j8
  · exact n11672_0_0j9
  · exact n11672_0_0j10
private theorem n11673_0_0j0 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11673_0_0v (by simp) n11673_0_0t0
private theorem n11673_0_0j1 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11673_0_0v (by simp) n11673_0_0t1
private theorem n11673_0_0j2 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11673_0_0v (by simp) n11673_0_0t2
private theorem n11673_0_0j3 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11673_0_0v (by simp) n11673_0_0t3
private theorem n11673_0_0j5 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11673_0_0v (by simp) n11673_0_0t5
private theorem n11673_0_0j6 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11673_0_0v (fun _ => activeSpan140) n11673_0_0t6
private theorem n11673_0_0j7 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11673_0_0v (by simp) n11673_0_0t7
private theorem n11673_0_0j8 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11673_0_0v (by simp) n11673_0_0t8
private theorem n11673_0_0j9 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11673_0_0v (by simp) n11673_0_0t9
private theorem n11673_0_0j4 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11673_valid endpointValue11674_valid endpointPass11673_4
private theorem n11673_0_0j10 : SpanFeatureComponent (atomOwner ⟨11673,by decide⟩) 140 (⟨3670471,5242880,by decide,by decide⟩ : ℚ) (⟨158565641,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11673_valid endpointValue11674_valid endpointPass11673_10
theorem atomReplay11673 : Numerics.SpanFeatureBounds (atomOwner ⟨11673,by decide⟩) (atomSpan ⟨11673,by decide⟩) (atomLeft ⟨11673,by decide⟩) (atomRight ⟨11673,by decide⟩) := by
  have hs : atomSpan ⟨11673,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11673,by decide⟩ = (⟨3670471,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11673,by decide⟩ = (⟨158565641,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11673_0_0j0
  · exact n11673_0_0j1
  · exact n11673_0_0j2
  · exact n11673_0_0j3
  · exact n11673_0_0j4
  · exact n11673_0_0j5
  · exact n11673_0_0j6
  · exact n11673_0_0j7
  · exact n11673_0_0j8
  · exact n11673_0_0j9
  · exact n11673_0_0j10
private theorem n11674_0_0j0 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11674_0_0v (by simp) n11674_0_0t0
private theorem n11674_0_0j1 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11674_0_0v (by simp) n11674_0_0t1
private theorem n11674_0_0j2 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11674_0_0v (by simp) n11674_0_0t2
private theorem n11674_0_0j3 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11674_0_0v (by simp) n11674_0_0t3
private theorem n11674_0_0j5 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11674_0_0v (by simp) n11674_0_0t5
private theorem n11674_0_0j6 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11674_0_0v (fun _ => activeSpan140) n11674_0_0t6
private theorem n11674_0_0j7 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11674_0_0v (by simp) n11674_0_0t7
private theorem n11674_0_0j8 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11674_0_0v (by simp) n11674_0_0t8
private theorem n11674_0_0j9 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11674_0_0v (by simp) n11674_0_0t9
private theorem n11674_0_0j4 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11674_valid endpointValue11675_valid endpointPass11674_4
private theorem n11674_0_0j10 : SpanFeatureComponent (atomOwner ⟨11674,by decide⟩) 140 (⟨158565641,226492416,by decide,by decide⟩ : ℚ) (⟨120977,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11674_valid endpointValue11675_valid endpointPass11674_10
theorem atomReplay11674 : Numerics.SpanFeatureBounds (atomOwner ⟨11674,by decide⟩) (atomSpan ⟨11674,by decide⟩) (atomLeft ⟨11674,by decide⟩) (atomRight ⟨11674,by decide⟩) := by
  have hs : atomSpan ⟨11674,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11674,by decide⟩ = (⟨158565641,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11674,by decide⟩ = (⟨120977,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11674_0_0j0
  · exact n11674_0_0j1
  · exact n11674_0_0j2
  · exact n11674_0_0j3
  · exact n11674_0_0j4
  · exact n11674_0_0j5
  · exact n11674_0_0j6
  · exact n11674_0_0j7
  · exact n11674_0_0j8
  · exact n11674_0_0j9
  · exact n11674_0_0j10
private theorem n11675_0_0j0 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11675_0_0v (by simp) n11675_0_0t0
private theorem n11675_0_0j1 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11675_0_0v (by simp) n11675_0_0t1
private theorem n11675_0_0j2 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11675_0_0v (by simp) n11675_0_0t2
private theorem n11675_0_0j3 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11675_0_0v (by simp) n11675_0_0t3
private theorem n11675_0_0j5 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11675_0_0v (by simp) n11675_0_0t5
private theorem n11675_0_0j6 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11675_0_0v (fun _ => activeSpan140) n11675_0_0t6
private theorem n11675_0_0j7 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11675_0_0v (by simp) n11675_0_0t7
private theorem n11675_0_0j8 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11675_0_0v (by simp) n11675_0_0t8
private theorem n11675_0_0j9 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11675_0_0v (by simp) n11675_0_0t9
private theorem n11675_0_0j4 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11675_valid endpointValue11676_valid endpointPass11675_4
private theorem n11675_0_0j10 : SpanFeatureComponent (atomOwner ⟨11675,by decide⟩) 140 (⟨120977,172800,by decide,by decide⟩ : ℚ) (⟨146822541,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11675_valid endpointValue11676_valid endpointPass11675_10
theorem atomReplay11675 : Numerics.SpanFeatureBounds (atomOwner ⟨11675,by decide⟩) (atomSpan ⟨11675,by decide⟩) (atomLeft ⟨11675,by decide⟩) (atomRight ⟨11675,by decide⟩) := by
  have hs : atomSpan ⟨11675,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11675,by decide⟩ = (⟨120977,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11675,by decide⟩ = (⟨146822541,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11675_0_0j0
  · exact n11675_0_0j1
  · exact n11675_0_0j2
  · exact n11675_0_0j3
  · exact n11675_0_0j4
  · exact n11675_0_0j5
  · exact n11675_0_0j6
  · exact n11675_0_0j7
  · exact n11675_0_0j8
  · exact n11675_0_0j9
  · exact n11675_0_0j10
private theorem n11676_0_0j0 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11676_0_0v (by simp) n11676_0_0t0
private theorem n11676_0_0j1 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11676_0_0v (by simp) n11676_0_0t1
private theorem n11676_0_0j2 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11676_0_0v (by simp) n11676_0_0t2
private theorem n11676_0_0j3 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11676_0_0v (by simp) n11676_0_0t3
private theorem n11676_0_0j5 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11676_0_0v (by simp) n11676_0_0t5
private theorem n11676_0_0j6 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11676_0_0v (fun _ => activeSpan140) n11676_0_0t6
private theorem n11676_0_0j7 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11676_0_0v (by simp) n11676_0_0t7
private theorem n11676_0_0j8 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11676_0_0v (by simp) n11676_0_0t8
private theorem n11676_0_0j9 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11676_0_0v (by simp) n11676_0_0t9
private theorem n11676_0_0j4 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11676_valid endpointValue11677_valid endpointPass11676_4
private theorem n11676_0_0j10 : SpanFeatureComponent (atomOwner ⟨11676,by decide⟩) 140 (⟨146822541,209715200,by decide,by decide⟩ : ℚ) (⟨495530479,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11676_valid endpointValue11677_valid endpointPass11676_10
theorem atomReplay11676 : Numerics.SpanFeatureBounds (atomOwner ⟨11676,by decide⟩) (atomSpan ⟨11676,by decide⟩) (atomLeft ⟨11676,by decide⟩) (atomRight ⟨11676,by decide⟩) := by
  have hs : atomSpan ⟨11676,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11676,by decide⟩ = (⟨146822541,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11676,by decide⟩ = (⟨495530479,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11676_0_0j0
  · exact n11676_0_0j1
  · exact n11676_0_0j2
  · exact n11676_0_0j3
  · exact n11676_0_0j4
  · exact n11676_0_0j5
  · exact n11676_0_0j6
  · exact n11676_0_0j7
  · exact n11676_0_0j8
  · exact n11676_0_0j9
  · exact n11676_0_0j10
private theorem n11677_0_0j0 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11677_0_0v (by simp) n11677_0_0t0
private theorem n11677_0_0j1 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11677_0_0v (by simp) n11677_0_0t1
private theorem n11677_0_0j2 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11677_0_0v (by simp) n11677_0_0t2
private theorem n11677_0_0j3 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11677_0_0v (by simp) n11677_0_0t3
private theorem n11677_0_0j5 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11677_0_0v (by simp) n11677_0_0t5
private theorem n11677_0_0j6 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11677_0_0v (fun _ => activeSpan140) n11677_0_0t6
private theorem n11677_0_0j7 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11677_0_0v (by simp) n11677_0_0t7
private theorem n11677_0_0j8 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11677_0_0v (by simp) n11677_0_0t8
private theorem n11677_0_0j9 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11677_0_0v (by simp) n11677_0_0t9
private theorem n11677_0_0j4 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11677_valid endpointValue11678_valid endpointPass11677_4
private theorem n11677_0_0j10 : SpanFeatureComponent (atomOwner ⟨11677,by decide⟩) 140 (⟨495530479,707788800,by decide,by decide⟩ : ℚ) (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11677_valid endpointValue11678_valid endpointPass11677_10
theorem atomReplay11677 : Numerics.SpanFeatureBounds (atomOwner ⟨11677,by decide⟩) (atomSpan ⟨11677,by decide⟩) (atomLeft ⟨11677,by decide⟩) (atomRight ⟨11677,by decide⟩) := by
  have hs : atomSpan ⟨11677,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11677,by decide⟩ = (⟨495530479,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11677,by decide⟩ = (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11677_0_0j0
  · exact n11677_0_0j1
  · exact n11677_0_0j2
  · exact n11677_0_0j3
  · exact n11677_0_0j4
  · exact n11677_0_0j5
  · exact n11677_0_0j6
  · exact n11677_0_0j7
  · exact n11677_0_0j8
  · exact n11677_0_0j9
  · exact n11677_0_0j10
private theorem n11678_0_0j0 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11678_0_0v (by simp) n11678_0_0t0
private theorem n11678_0_0j1 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11678_0_0v (by simp) n11678_0_0t1
private theorem n11678_0_0j2 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11678_0_0v (by simp) n11678_0_0t2
private theorem n11678_0_0j3 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11678_0_0v (by simp) n11678_0_0t3
private theorem n11678_0_0j5 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11678_0_0v (by simp) n11678_0_0t5
private theorem n11678_0_0j6 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11678_0_0v (fun _ => activeSpan140) n11678_0_0t6
private theorem n11678_0_0j7 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11678_0_0v (by simp) n11678_0_0t7
private theorem n11678_0_0j8 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11678_0_0v (by simp) n11678_0_0t8
private theorem n11678_0_0j9 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11678_0_0v (by simp) n11678_0_0t9
private theorem n11678_0_0j4 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11678_valid endpointValue11679_valid endpointPass11678_4
private theorem n11678_0_0j10 : SpanFeatureComponent (atomOwner ⟨11678,by decide⟩) 140 (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) (⟨458833,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11678_valid endpointValue11679_valid endpointPass11678_10
theorem atomReplay11678 : Numerics.SpanFeatureBounds (atomOwner ⟨11678,by decide⟩) (atomSpan ⟨11678,by decide⟩) (atomLeft ⟨11678,by decide⟩) (atomRight ⟨11678,by decide⟩) := by
  have hs : atomSpan ⟨11678,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11678,by decide⟩ = (⟨792856001,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11678,by decide⟩ = (⟨458833,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11678_0_0j0
  · exact n11678_0_0j1
  · exact n11678_0_0j2
  · exact n11678_0_0j3
  · exact n11678_0_0j4
  · exact n11678_0_0j5
  · exact n11678_0_0j6
  · exact n11678_0_0j7
  · exact n11678_0_0j8
  · exact n11678_0_0j9
  · exact n11678_0_0j10
private theorem n11679_0_0j0 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11679_0_0v (by simp) n11679_0_0t0
private theorem n11679_0_0j1 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11679_0_0v (by simp) n11679_0_0t1
private theorem n11679_0_0j2 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11679_0_0v (by simp) n11679_0_0t2
private theorem n11679_0_0j3 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11679_0_0v (by simp) n11679_0_0t3
private theorem n11679_0_0j5 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11679_0_0v (by simp) n11679_0_0t5
private theorem n11679_0_0j6 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11679_0_0v (fun _ => activeSpan140) n11679_0_0t6
private theorem n11679_0_0j7 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11679_0_0v (by simp) n11679_0_0t7
private theorem n11679_0_0j8 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11679_0_0v (by simp) n11679_0_0t8
private theorem n11679_0_0j9 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11679_0_0v (by simp) n11679_0_0t9
private theorem n11679_0_0j4 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11679_valid endpointValue11680_valid endpointPass11679_4
private theorem n11679_0_0j10 : SpanFeatureComponent (atomOwner ⟨11679,by decide⟩) 140 (⟨458833,655360,by decide,by decide⟩ : ℚ) (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11679_valid endpointValue11680_valid endpointPass11679_10
theorem atomReplay11679 : Numerics.SpanFeatureBounds (atomOwner ⟨11679,by decide⟩) (atomSpan ⟨11679,by decide⟩) (atomLeft ⟨11679,by decide⟩) (atomRight ⟨11679,by decide⟩) := by
  have hs : atomSpan ⟨11679,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11679,by decide⟩ = (⟨458833,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11679,by decide⟩ = (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11679_0_0j0
  · exact n11679_0_0j1
  · exact n11679_0_0j2
  · exact n11679_0_0j3
  · exact n11679_0_0j4
  · exact n11679_0_0j5
  · exact n11679_0_0j6
  · exact n11679_0_0j7
  · exact n11679_0_0j8
  · exact n11679_0_0j9
  · exact n11679_0_0j10

theorem replayPart364 : CoversIndices AtomReplayed 11648 11680 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11648 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11648
  · intro h
    exact atomReplay11649
  · intro h
    exact atomReplay11650
  · intro h
    exact atomReplay11651
  · intro h
    exact atomReplay11652
  · intro h
    exact atomReplay11653
  · intro h
    exact atomReplay11654
  · intro h
    exact atomReplay11655
  · intro h
    exact atomReplay11656
  · intro h
    exact atomReplay11657
  · intro h
    exact atomReplay11658
  · intro h
    exact atomReplay11659
  · intro h
    exact atomReplay11660
  · intro h
    exact atomReplay11661
  · intro h
    exact atomReplay11662
  · intro h
    exact atomReplay11663
  · intro h
    exact atomReplay11664
  · intro h
    exact atomReplay11665
  · intro h
    exact atomReplay11666
  · intro h
    exact atomReplay11667
  · intro h
    exact atomReplay11668
  · intro h
    exact atomReplay11669
  · intro h
    exact atomReplay11670
  · intro h
    exact atomReplay11671
  · intro h
    exact atomReplay11672
  · intro h
    exact atomReplay11673
  · intro h
    exact atomReplay11674
  · intro h
    exact atomReplay11675
  · intro h
    exact atomReplay11676
  · intro h
    exact atomReplay11677
  · intro h
    exact atomReplay11678
  · intro h
    exact atomReplay11679
end Frankl.CertificateFeature
