import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part359
import Frankl.CertificateFeatureReplay.Part357
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11488_0_0j0 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11488_0_0v (by simp) n11488_0_0t0
private theorem n11488_0_0j1 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11488_0_0v (by simp) n11488_0_0t1
private theorem n11488_0_0j2 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11488_0_0v (by simp) n11488_0_0t2
private theorem n11488_0_0j3 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11488_0_0v (by simp) n11488_0_0t3
private theorem n11488_0_0j5 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11488_0_0v (by simp) n11488_0_0t5
private theorem n11488_0_0j6 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11488_0_0v (fun _ => activeSpan139) n11488_0_0t6
private theorem n11488_0_0j7 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11488_0_0v (by simp) n11488_0_0t7
private theorem n11488_0_0j8 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11488_0_0v (by simp) n11488_0_0t8
private theorem n11488_0_0j9 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11488_0_0v (by simp) n11488_0_0t9
private theorem n11488_0_0j4 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11488_valid endpointValue11489_valid endpointPass11488_4
private theorem n11488_0_0j10 : SpanFeatureComponent (atomOwner ⟨11488,by decide⟩) 139 (⟨285887,409600,by decide,by decide⟩ : ℚ) (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11488_valid endpointValue11489_valid endpointPass11488_10
theorem atomReplay11488 : Numerics.SpanFeatureBounds (atomOwner ⟨11488,by decide⟩) (atomSpan ⟨11488,by decide⟩) (atomLeft ⟨11488,by decide⟩) (atomRight ⟨11488,by decide⟩) := by
  have hs : atomSpan ⟨11488,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11488,by decide⟩ = (⟨285887,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11488,by decide⟩ = (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11488_0_0j0
  · exact n11488_0_0j1
  · exact n11488_0_0j2
  · exact n11488_0_0j3
  · exact n11488_0_0j4
  · exact n11488_0_0j5
  · exact n11488_0_0j6
  · exact n11488_0_0j7
  · exact n11488_0_0j8
  · exact n11488_0_0j9
  · exact n11488_0_0j10
private theorem n11489_0_0j0 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11489_0_0v (by simp) n11489_0_0t0
private theorem n11489_0_0j1 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11489_0_0v (by simp) n11489_0_0t1
private theorem n11489_0_0j2 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11489_0_0v (by simp) n11489_0_0t2
private theorem n11489_0_0j3 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11489_0_0v (by simp) n11489_0_0t3
private theorem n11489_0_0j5 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11489_0_0v (by simp) n11489_0_0t5
private theorem n11489_0_0j6 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11489_0_0v (fun _ => activeSpan139) n11489_0_0t6
private theorem n11489_0_0j7 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11489_0_0v (by simp) n11489_0_0t7
private theorem n11489_0_0j8 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11489_0_0v (by simp) n11489_0_0t8
private theorem n11489_0_0j9 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11489_0_0v (by simp) n11489_0_0t9
private theorem n11489_0_0j4 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11489_valid endpointValue11490_valid endpointPass11489_4
private theorem n11489_0_0j10 : SpanFeatureComponent (atomOwner ⟨11489,by decide⟩) 139 (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) (⟨98807983,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11489_valid endpointValue11490_valid endpointPass11489_10
theorem atomReplay11489 : Numerics.SpanFeatureBounds (atomOwner ⟨11489,by decide⟩) (atomSpan ⟨11489,by decide⟩) (atomLeft ⟨11489,by decide⟩) (atomRight ⟨11489,by decide⟩) := by
  have hs : atomSpan ⟨11489,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11489,by decide⟩ = (⟨3952210679,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11489,by decide⟩ = (⟨98807983,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11489_0_0j0
  · exact n11489_0_0j1
  · exact n11489_0_0j2
  · exact n11489_0_0j3
  · exact n11489_0_0j4
  · exact n11489_0_0j5
  · exact n11489_0_0j6
  · exact n11489_0_0j7
  · exact n11489_0_0j8
  · exact n11489_0_0j9
  · exact n11489_0_0j10
private theorem n11490_0_0j0 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11490_0_0v (by simp) n11490_0_0t0
private theorem n11490_0_0j1 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11490_0_0v (by simp) n11490_0_0t1
private theorem n11490_0_0j2 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11490_0_0v (by simp) n11490_0_0t2
private theorem n11490_0_0j3 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11490_0_0v (by simp) n11490_0_0t3
private theorem n11490_0_0j5 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11490_0_0v (by simp) n11490_0_0t5
private theorem n11490_0_0j6 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11490_0_0v (fun _ => activeSpan139) n11490_0_0t6
private theorem n11490_0_0j7 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11490_0_0v (by simp) n11490_0_0t7
private theorem n11490_0_0j8 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11490_0_0v (by simp) n11490_0_0t8
private theorem n11490_0_0j9 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11490_0_0v (by simp) n11490_0_0t9
private theorem n11490_0_0j4 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11490_valid endpointValue11491_valid endpointPass11490_4
private theorem n11490_0_0j10 : SpanFeatureComponent (atomOwner ⟨11490,by decide⟩) 139 (⟨98807983,141557760,by decide,by decide⟩ : ℚ) (⟨29277243,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11490_valid endpointValue11491_valid endpointPass11490_10
theorem atomReplay11490 : Numerics.SpanFeatureBounds (atomOwner ⟨11490,by decide⟩) (atomSpan ⟨11490,by decide⟩) (atomLeft ⟨11490,by decide⟩) (atomRight ⟨11490,by decide⟩) := by
  have hs : atomSpan ⟨11490,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11490,by decide⟩ = (⟨98807983,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11490,by decide⟩ = (⟨29277243,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11490_0_0j0
  · exact n11490_0_0j1
  · exact n11490_0_0j2
  · exact n11490_0_0j3
  · exact n11490_0_0j4
  · exact n11490_0_0j5
  · exact n11490_0_0j6
  · exact n11490_0_0j7
  · exact n11490_0_0j8
  · exact n11490_0_0j9
  · exact n11490_0_0j10
private theorem n11491_0_0j0 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11491_0_0v (by simp) n11491_0_0t0
private theorem n11491_0_0j1 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11491_0_0v (by simp) n11491_0_0t1
private theorem n11491_0_0j2 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11491_0_0v (by simp) n11491_0_0t2
private theorem n11491_0_0j3 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11491_0_0v (by simp) n11491_0_0t3
private theorem n11491_0_0j5 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11491_0_0v (by simp) n11491_0_0t5
private theorem n11491_0_0j6 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11491_0_0v (fun _ => activeSpan139) n11491_0_0t6
private theorem n11491_0_0j7 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11491_0_0v (by simp) n11491_0_0t7
private theorem n11491_0_0j8 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11491_0_0v (by simp) n11491_0_0t8
private theorem n11491_0_0j9 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11491_0_0v (by simp) n11491_0_0t9
private theorem n11491_0_0j4 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11491_valid endpointValue11492_valid endpointPass11491_4
private theorem n11491_0_0j10 : SpanFeatureComponent (atomOwner ⟨11491,by decide⟩) 139 (⟨29277243,41943040,by decide,by decide⟩ : ℚ) (⟨61758377,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11491_valid endpointValue11492_valid endpointPass11491_10
theorem atomReplay11491 : Numerics.SpanFeatureBounds (atomOwner ⟨11491,by decide⟩) (atomSpan ⟨11491,by decide⟩) (atomLeft ⟨11491,by decide⟩) (atomRight ⟨11491,by decide⟩) := by
  have hs : atomSpan ⟨11491,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11491,by decide⟩ = (⟨29277243,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11491,by decide⟩ = (⟨61758377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11491_0_0j0
  · exact n11491_0_0j1
  · exact n11491_0_0j2
  · exact n11491_0_0j3
  · exact n11491_0_0j4
  · exact n11491_0_0j5
  · exact n11491_0_0j6
  · exact n11491_0_0j7
  · exact n11491_0_0j8
  · exact n11491_0_0j9
  · exact n11491_0_0j10
private theorem n11492_0_0j0 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11492_0_0v (by simp) n11492_0_0t0
private theorem n11492_0_0j1 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11492_0_0v (by simp) n11492_0_0t1
private theorem n11492_0_0j2 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11492_0_0v (by simp) n11492_0_0t2
private theorem n11492_0_0j3 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11492_0_0v (by simp) n11492_0_0t3
private theorem n11492_0_0j5 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11492_0_0v (by simp) n11492_0_0t5
private theorem n11492_0_0j6 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11492_0_0v (fun _ => activeSpan139) n11492_0_0t6
private theorem n11492_0_0j7 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11492_0_0v (by simp) n11492_0_0t7
private theorem n11492_0_0j8 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11492_0_0v (by simp) n11492_0_0t8
private theorem n11492_0_0j9 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11492_0_0v (by simp) n11492_0_0t9
private theorem n11492_0_0j4 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11492_valid endpointValue11493_valid endpointPass11492_4
private theorem n11492_0_0j10 : SpanFeatureComponent (atomOwner ⟨11492,by decide⟩) 139 (⟨61758377,88473600,by decide,by decide⟩ : ℚ) (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11492_valid endpointValue11493_valid endpointPass11492_10
theorem atomReplay11492 : Numerics.SpanFeatureBounds (atomOwner ⟨11492,by decide⟩) (atomSpan ⟨11492,by decide⟩) (atomLeft ⟨11492,by decide⟩) (atomRight ⟨11492,by decide⟩) := by
  have hs : atomSpan ⟨11492,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11492,by decide⟩ = (⟨61758377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11492,by decide⟩ = (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11492_0_0j0
  · exact n11492_0_0j1
  · exact n11492_0_0j2
  · exact n11492_0_0j3
  · exact n11492_0_0j4
  · exact n11492_0_0j5
  · exact n11492_0_0j6
  · exact n11492_0_0j7
  · exact n11492_0_0j8
  · exact n11492_0_0j9
  · exact n11492_0_0j10
private theorem n11493_0_0j0 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11493_0_0v (by simp) n11493_0_0t0
private theorem n11493_0_0j1 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11493_0_0v (by simp) n11493_0_0t1
private theorem n11493_0_0j2 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11493_0_0v (by simp) n11493_0_0t2
private theorem n11493_0_0j3 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11493_0_0v (by simp) n11493_0_0t3
private theorem n11493_0_0j5 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11493_0_0v (by simp) n11493_0_0t5
private theorem n11493_0_0j6 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11493_0_0v (fun _ => activeSpan139) n11493_0_0t6
private theorem n11493_0_0j7 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11493_0_0v (by simp) n11493_0_0t7
private theorem n11493_0_0j8 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11493_0_0v (by simp) n11493_0_0t8
private theorem n11493_0_0j9 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11493_0_0v (by simp) n11493_0_0t9
private theorem n11493_0_0j4 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11493_valid endpointValue11494_valid endpointPass11493_4
private theorem n11493_0_0j10 : SpanFeatureComponent (atomOwner ⟨11493,by decide⟩) 139 (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) (⟨18299779,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11493_valid endpointValue11494_valid endpointPass11493_10
theorem atomReplay11493 : Numerics.SpanFeatureBounds (atomOwner ⟨11493,by decide⟩) (atomSpan ⟨11493,by decide⟩) (atomLeft ⟨11493,by decide⟩) (atomRight ⟨11493,by decide⟩) := by
  have hs : atomSpan ⟨11493,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11493,by decide⟩ = (⟨3952644283,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11493,by decide⟩ = (⟨18299779,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11493_0_0j0
  · exact n11493_0_0j1
  · exact n11493_0_0j2
  · exact n11493_0_0j3
  · exact n11493_0_0j4
  · exact n11493_0_0j5
  · exact n11493_0_0j6
  · exact n11493_0_0j7
  · exact n11493_0_0j8
  · exact n11493_0_0j9
  · exact n11493_0_0j10
private theorem n11494_0_0j0 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11494_0_0v (by simp) n11494_0_0t0
private theorem n11494_0_0j1 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11494_0_0v (by simp) n11494_0_0t1
private theorem n11494_0_0j2 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11494_0_0v (by simp) n11494_0_0t2
private theorem n11494_0_0j3 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11494_0_0v (by simp) n11494_0_0t3
private theorem n11494_0_0j5 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11494_0_0v (by simp) n11494_0_0t5
private theorem n11494_0_0j6 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11494_0_0v (fun _ => activeSpan139) n11494_0_0t6
private theorem n11494_0_0j7 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11494_0_0v (by simp) n11494_0_0t7
private theorem n11494_0_0j8 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11494_0_0v (by simp) n11494_0_0t8
private theorem n11494_0_0j9 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11494_0_0v (by simp) n11494_0_0t9
private theorem n11494_0_0j4 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11494_valid endpointValue11495_valid endpointPass11494_4
private theorem n11494_0_0j10 : SpanFeatureComponent (atomOwner ⟨11494,by decide⟩) 139 (⟨18299779,26214400,by decide,by decide⟩ : ℚ) (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11494_valid endpointValue11495_valid endpointPass11494_10
theorem atomReplay11494 : Numerics.SpanFeatureBounds (atomOwner ⟨11494,by decide⟩) (atomSpan ⟨11494,by decide⟩) (atomLeft ⟨11494,by decide⟩) (atomRight ⟨11494,by decide⟩) := by
  have hs : atomSpan ⟨11494,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11494,by decide⟩ = (⟨18299779,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11494,by decide⟩ = (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11494_0_0j0
  · exact n11494_0_0j1
  · exact n11494_0_0j2
  · exact n11494_0_0j3
  · exact n11494_0_0j4
  · exact n11494_0_0j5
  · exact n11494_0_0j6
  · exact n11494_0_0j7
  · exact n11494_0_0j8
  · exact n11494_0_0j9
  · exact n11494_0_0j10
private theorem n11495_0_0j0 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11495_0_0v (by simp) n11495_0_0t0
private theorem n11495_0_0j1 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11495_0_0v (by simp) n11495_0_0t1
private theorem n11495_0_0j2 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11495_0_0v (by simp) n11495_0_0t2
private theorem n11495_0_0j3 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11495_0_0v (by simp) n11495_0_0t3
private theorem n11495_0_0j5 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11495_0_0v (by simp) n11495_0_0t5
private theorem n11495_0_0j6 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11495_0_0v (fun _ => activeSpan139) n11495_0_0t6
private theorem n11495_0_0j7 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11495_0_0v (by simp) n11495_0_0t7
private theorem n11495_0_0j8 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11495_0_0v (by simp) n11495_0_0t8
private theorem n11495_0_0j9 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11495_0_0v (by simp) n11495_0_0t9
private theorem n11495_0_0j4 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11495_valid endpointValue11496_valid endpointPass11495_4
private theorem n11495_0_0j10 : SpanFeatureComponent (atomOwner ⟨11495,by decide⟩) 139 (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) (⟨24127,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11495_valid endpointValue11496_valid endpointPass11495_10
theorem atomReplay11495 : Numerics.SpanFeatureBounds (atomOwner ⟨11495,by decide⟩) (atomSpan ⟨11495,by decide⟩) (atomLeft ⟨11495,by decide⟩) (atomRight ⟨11495,by decide⟩) := by
  have hs : atomSpan ⟨11495,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11495,by decide⟩ = (⟨790572013,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11495,by decide⟩ = (⟨24127,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11495_0_0j0
  · exact n11495_0_0j1
  · exact n11495_0_0j2
  · exact n11495_0_0j3
  · exact n11495_0_0j4
  · exact n11495_0_0j5
  · exact n11495_0_0j6
  · exact n11495_0_0j7
  · exact n11495_0_0j8
  · exact n11495_0_0j9
  · exact n11495_0_0j10
private theorem n11496_0_0j0 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11496_0_0v (by simp) n11496_0_0t0
private theorem n11496_0_0j1 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11496_0_0v (by simp) n11496_0_0t1
private theorem n11496_0_0j2 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11496_0_0v (by simp) n11496_0_0t2
private theorem n11496_0_0j3 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11496_0_0v (by simp) n11496_0_0t3
private theorem n11496_0_0j5 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11496_0_0v (by simp) n11496_0_0t5
private theorem n11496_0_0j6 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11496_0_0v (fun _ => activeSpan139) n11496_0_0t6
private theorem n11496_0_0j7 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11496_0_0v (by simp) n11496_0_0t7
private theorem n11496_0_0j8 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11496_0_0v (by simp) n11496_0_0t8
private theorem n11496_0_0j9 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11496_0_0v (by simp) n11496_0_0t9
private theorem n11496_0_0j4 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11496_valid endpointValue11497_valid endpointPass11496_4
private theorem n11496_0_0j10 : SpanFeatureComponent (atomOwner ⟨11496,by decide⟩) 139 (⟨24127,34560,by decide,by decide⟩ : ℚ) (⟨146410189,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11496_valid endpointValue11497_valid endpointPass11496_10
theorem atomReplay11496 : Numerics.SpanFeatureBounds (atomOwner ⟨11496,by decide⟩) (atomSpan ⟨11496,by decide⟩) (atomLeft ⟨11496,by decide⟩) (atomRight ⟨11496,by decide⟩) := by
  have hs : atomSpan ⟨11496,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11496,by decide⟩ = (⟨24127,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11496,by decide⟩ = (⟨146410189,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11496_0_0j0
  · exact n11496_0_0j1
  · exact n11496_0_0j2
  · exact n11496_0_0j3
  · exact n11496_0_0j4
  · exact n11496_0_0j5
  · exact n11496_0_0j6
  · exact n11496_0_0j7
  · exact n11496_0_0j8
  · exact n11496_0_0j9
  · exact n11496_0_0j10
private theorem n11497_0_0j0 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11497_0_0v (by simp) n11497_0_0t0
private theorem n11497_0_0j1 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11497_0_0v (by simp) n11497_0_0t1
private theorem n11497_0_0j2 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11497_0_0v (by simp) n11497_0_0t2
private theorem n11497_0_0j3 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11497_0_0v (by simp) n11497_0_0t3
private theorem n11497_0_0j5 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11497_0_0v (by simp) n11497_0_0t5
private theorem n11497_0_0j6 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11497_0_0v (fun _ => activeSpan139) n11497_0_0t6
private theorem n11497_0_0j7 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11497_0_0v (by simp) n11497_0_0t7
private theorem n11497_0_0j8 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11497_0_0v (by simp) n11497_0_0t8
private theorem n11497_0_0j9 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11497_0_0v (by simp) n11497_0_0t9
private theorem n11497_0_0j4 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11497_valid endpointValue11498_valid endpointPass11497_4
private theorem n11497_0_0j10 : SpanFeatureComponent (atomOwner ⟨11497,by decide⟩) 139 (⟨146410189,209715200,by decide,by decide⟩ : ℚ) (⟨494147791,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11497_valid endpointValue11498_valid endpointPass11497_10
theorem atomReplay11497 : Numerics.SpanFeatureBounds (atomOwner ⟨11497,by decide⟩) (atomSpan ⟨11497,by decide⟩) (atomLeft ⟨11497,by decide⟩) (atomRight ⟨11497,by decide⟩) := by
  have hs : atomSpan ⟨11497,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11497,by decide⟩ = (⟨146410189,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11497,by decide⟩ = (⟨494147791,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11497_0_0j0
  · exact n11497_0_0j1
  · exact n11497_0_0j2
  · exact n11497_0_0j3
  · exact n11497_0_0j4
  · exact n11497_0_0j5
  · exact n11497_0_0j6
  · exact n11497_0_0j7
  · exact n11497_0_0j8
  · exact n11497_0_0j9
  · exact n11497_0_0j10
private theorem n11498_0_0j0 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11498_0_0v (by simp) n11498_0_0t0
private theorem n11498_0_0j1 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11498_0_0v (by simp) n11498_0_0t1
private theorem n11498_0_0j2 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11498_0_0v (by simp) n11498_0_0t2
private theorem n11498_0_0j3 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11498_0_0v (by simp) n11498_0_0t3
private theorem n11498_0_0j5 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11498_0_0v (by simp) n11498_0_0t5
private theorem n11498_0_0j6 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11498_0_0v (fun _ => activeSpan139) n11498_0_0t6
private theorem n11498_0_0j7 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11498_0_0v (by simp) n11498_0_0t7
private theorem n11498_0_0j8 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11498_0_0v (by simp) n11498_0_0t8
private theorem n11498_0_0j9 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11498_0_0v (by simp) n11498_0_0t9
private theorem n11498_0_0j4 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11498_valid endpointValue11499_valid endpointPass11498_4
private theorem n11498_0_0j10 : SpanFeatureComponent (atomOwner ⟨11498,by decide⟩) 139 (⟨494147791,707788800,by decide,by decide⟩ : ℚ) (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11498_valid endpointValue11499_valid endpointPass11498_10
theorem atomReplay11498 : Numerics.SpanFeatureBounds (atomOwner ⟨11498,by decide⟩) (atomSpan ⟨11498,by decide⟩) (atomLeft ⟨11498,by decide⟩) (atomRight ⟨11498,by decide⟩) := by
  have hs : atomSpan ⟨11498,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11498,by decide⟩ = (⟨494147791,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11498,by decide⟩ = (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11498_0_0j0
  · exact n11498_0_0j1
  · exact n11498_0_0j2
  · exact n11498_0_0j3
  · exact n11498_0_0j4
  · exact n11498_0_0j5
  · exact n11498_0_0j6
  · exact n11498_0_0j7
  · exact n11498_0_0j8
  · exact n11498_0_0j9
  · exact n11498_0_0j10
private theorem n11499_0_0j0 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11499_0_0v (by simp) n11499_0_0t0
private theorem n11499_0_0j1 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11499_0_0v (by simp) n11499_0_0t1
private theorem n11499_0_0j2 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11499_0_0v (by simp) n11499_0_0t2
private theorem n11499_0_0j3 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11499_0_0v (by simp) n11499_0_0t3
private theorem n11499_0_0j5 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11499_0_0v (by simp) n11499_0_0t5
private theorem n11499_0_0j6 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11499_0_0v (fun _ => activeSpan139) n11499_0_0t6
private theorem n11499_0_0j7 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11499_0_0v (by simp) n11499_0_0t7
private theorem n11499_0_0j8 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11499_0_0v (by simp) n11499_0_0t8
private theorem n11499_0_0j9 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11499_0_0v (by simp) n11499_0_0t9
private theorem n11499_0_0j4 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11499_valid endpointValue11500_valid endpointPass11499_4
private theorem n11499_0_0j10 : SpanFeatureComponent (atomOwner ⟨11499,by decide⟩) 139 (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) (⟨457569,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11499_valid endpointValue11500_valid endpointPass11499_10
theorem atomReplay11499 : Numerics.SpanFeatureBounds (atomOwner ⟨11499,by decide⟩) (atomSpan ⟨11499,by decide⟩) (atomLeft ⟨11499,by decide⟩) (atomRight ⟨11499,by decide⟩) := by
  have hs : atomSpan ⟨11499,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11499,by decide⟩ = (⟨3953289349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11499,by decide⟩ = (⟨457569,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11499_0_0j0
  · exact n11499_0_0j1
  · exact n11499_0_0j2
  · exact n11499_0_0j3
  · exact n11499_0_0j4
  · exact n11499_0_0j5
  · exact n11499_0_0j6
  · exact n11499_0_0j7
  · exact n11499_0_0j8
  · exact n11499_0_0j9
  · exact n11499_0_0j10
private theorem n11500_0_0j0 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11500_0_0v (by simp) n11500_0_0t0
private theorem n11500_0_0j1 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11500_0_0v (by simp) n11500_0_0t1
private theorem n11500_0_0j2 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11500_0_0v (by simp) n11500_0_0t2
private theorem n11500_0_0j3 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11500_0_0v (by simp) n11500_0_0t3
private theorem n11500_0_0j5 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11500_0_0v (by simp) n11500_0_0t5
private theorem n11500_0_0j6 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11500_0_0v (fun _ => activeSpan139) n11500_0_0t6
private theorem n11500_0_0j7 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11500_0_0v (by simp) n11500_0_0t7
private theorem n11500_0_0j8 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11500_0_0v (by simp) n11500_0_0t8
private theorem n11500_0_0j9 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11500_0_0v (by simp) n11500_0_0t9
private theorem n11500_0_0j4 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11500_valid endpointValue11501_valid endpointPass11500_4
private theorem n11500_0_0j10 : SpanFeatureComponent (atomOwner ⟨11500,by decide⟩) 139 (⟨457569,655360,by decide,by decide⟩ : ℚ) (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11500_valid endpointValue11501_valid endpointPass11500_10
theorem atomReplay11500 : Numerics.SpanFeatureBounds (atomOwner ⟨11500,by decide⟩) (atomSpan ⟨11500,by decide⟩) (atomLeft ⟨11500,by decide⟩) (atomRight ⟨11500,by decide⟩) := by
  have hs : atomSpan ⟨11500,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11500,by decide⟩ = (⟨457569,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11500,by decide⟩ = (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11500_0_0j0
  · exact n11500_0_0j1
  · exact n11500_0_0j2
  · exact n11500_0_0j3
  · exact n11500_0_0j4
  · exact n11500_0_0j5
  · exact n11500_0_0j6
  · exact n11500_0_0j7
  · exact n11500_0_0j8
  · exact n11500_0_0j9
  · exact n11500_0_0j10
private theorem n11501_0_0j0 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11501_0_0v (by simp) n11501_0_0t0
private theorem n11501_0_0j1 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11501_0_0v (by simp) n11501_0_0t1
private theorem n11501_0_0j2 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11501_0_0v (by simp) n11501_0_0t2
private theorem n11501_0_0j3 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11501_0_0v (by simp) n11501_0_0t3
private theorem n11501_0_0j5 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11501_0_0v (by simp) n11501_0_0t5
private theorem n11501_0_0j6 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11501_0_0v (fun _ => activeSpan139) n11501_0_0t6
private theorem n11501_0_0j7 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11501_0_0v (by simp) n11501_0_0t7
private theorem n11501_0_0j8 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11501_0_0v (by simp) n11501_0_0t8
private theorem n11501_0_0j9 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11501_0_0v (by simp) n11501_0_0t9
private theorem n11501_0_0j4 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11501_valid endpointValue11502_valid endpointPass11501_4
private theorem n11501_0_0j10 : SpanFeatureComponent (atomOwner ⟨11501,by decide⟩) 139 (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) (⟨494201141,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11501_valid endpointValue11502_valid endpointPass11501_10
theorem atomReplay11501 : Numerics.SpanFeatureBounds (atomOwner ⟨11501,by decide⟩) (atomSpan ⟨11501,by decide⟩) (atomLeft ⟨11501,by decide⟩) (atomRight ⟨11501,by decide⟩) := by
  have hs : atomSpan ⟨11501,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11501,by decide⟩ = (⟨790700551,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11501,by decide⟩ = (⟨494201141,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11501_0_0j0
  · exact n11501_0_0j1
  · exact n11501_0_0j2
  · exact n11501_0_0j3
  · exact n11501_0_0j4
  · exact n11501_0_0j5
  · exact n11501_0_0j6
  · exact n11501_0_0j7
  · exact n11501_0_0j8
  · exact n11501_0_0j9
  · exact n11501_0_0j10
private theorem n11502_0_0j0 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11502_0_0v (by simp) n11502_0_0t0
private theorem n11502_0_0j1 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11502_0_0v (by simp) n11502_0_0t1
private theorem n11502_0_0j2 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11502_0_0v (by simp) n11502_0_0t2
private theorem n11502_0_0j3 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11502_0_0v (by simp) n11502_0_0t3
private theorem n11502_0_0j5 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11502_0_0v (by simp) n11502_0_0t5
private theorem n11502_0_0j6 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11502_0_0v (fun _ => activeSpan139) n11502_0_0t6
private theorem n11502_0_0j7 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11502_0_0v (by simp) n11502_0_0t7
private theorem n11502_0_0j8 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11502_0_0v (by simp) n11502_0_0t8
private theorem n11502_0_0j9 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11502_0_0v (by simp) n11502_0_0t9
private theorem n11502_0_0j4 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11502_valid endpointValue11503_valid endpointPass11502_4
private theorem n11502_0_0j10 : SpanFeatureComponent (atomOwner ⟨11502,by decide⟩) 139 (⟨494201141,707788800,by decide,by decide⟩ : ℚ) (⟨146433899,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11502_valid endpointValue11503_valid endpointPass11502_10
theorem atomReplay11502 : Numerics.SpanFeatureBounds (atomOwner ⟨11502,by decide⟩) (atomSpan ⟨11502,by decide⟩) (atomLeft ⟨11502,by decide⟩) (atomRight ⟨11502,by decide⟩) := by
  have hs : atomSpan ⟨11502,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11502,by decide⟩ = (⟨494201141,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11502,by decide⟩ = (⟨146433899,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11502_0_0j0
  · exact n11502_0_0j1
  · exact n11502_0_0j2
  · exact n11502_0_0j3
  · exact n11502_0_0j4
  · exact n11502_0_0j5
  · exact n11502_0_0j6
  · exact n11502_0_0j7
  · exact n11502_0_0j8
  · exact n11502_0_0j9
  · exact n11502_0_0j10
private theorem n11503_0_0j0 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11503_0_0v (by simp) n11503_0_0t0
private theorem n11503_0_0j1 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11503_0_0v (by simp) n11503_0_0t1
private theorem n11503_0_0j2 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11503_0_0v (by simp) n11503_0_0t2
private theorem n11503_0_0j3 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11503_0_0v (by simp) n11503_0_0t3
private theorem n11503_0_0j5 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11503_0_0v (by simp) n11503_0_0t5
private theorem n11503_0_0j6 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11503_0_0v (fun _ => activeSpan139) n11503_0_0t6
private theorem n11503_0_0j7 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11503_0_0v (by simp) n11503_0_0t7
private theorem n11503_0_0j8 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11503_0_0v (by simp) n11503_0_0t8
private theorem n11503_0_0j9 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11503_0_0v (by simp) n11503_0_0t9
private theorem n11503_0_0j4 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11503_valid endpointValue11504_valid endpointPass11503_4
private theorem n11503_0_0j10 : SpanFeatureComponent (atomOwner ⟨11503,by decide⟩) 139 (⟨146433899,209715200,by decide,by decide⟩ : ℚ) (⟨7722307,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11503_valid endpointValue11504_valid endpointPass11503_10
theorem atomReplay11503 : Numerics.SpanFeatureBounds (atomOwner ⟨11503,by decide⟩) (atomSpan ⟨11503,by decide⟩) (atomLeft ⟨11503,by decide⟩) (atomRight ⟨11503,by decide⟩) := by
  have hs : atomSpan ⟨11503,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11503,by decide⟩ = (⟨146433899,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11503,by decide⟩ = (⟨7722307,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11503_0_0j0
  · exact n11503_0_0j1
  · exact n11503_0_0j2
  · exact n11503_0_0j3
  · exact n11503_0_0j4
  · exact n11503_0_0j5
  · exact n11503_0_0j6
  · exact n11503_0_0j7
  · exact n11503_0_0j8
  · exact n11503_0_0j9
  · exact n11503_0_0j10
private theorem n11504_0_0j0 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11504_0_0v (by simp) n11504_0_0t0
private theorem n11504_0_0j1 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11504_0_0v (by simp) n11504_0_0t1
private theorem n11504_0_0j2 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11504_0_0v (by simp) n11504_0_0t2
private theorem n11504_0_0j3 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11504_0_0v (by simp) n11504_0_0t3
private theorem n11504_0_0j5 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11504_0_0v (by simp) n11504_0_0t5
private theorem n11504_0_0j6 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11504_0_0v (fun _ => activeSpan139) n11504_0_0t6
private theorem n11504_0_0j7 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11504_0_0v (by simp) n11504_0_0t7
private theorem n11504_0_0j8 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11504_0_0v (by simp) n11504_0_0t8
private theorem n11504_0_0j9 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11504_0_0v (by simp) n11504_0_0t9
private theorem n11504_0_0j4 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11504_valid endpointValue11505_valid endpointPass11504_4
private theorem n11504_0_0j10 : SpanFeatureComponent (atomOwner ⟨11504,by decide⟩) 139 (⟨7722307,11059200,by decide,by decide⟩ : ℚ) (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11504_valid endpointValue11505_valid endpointPass11504_10
theorem atomReplay11504 : Numerics.SpanFeatureBounds (atomOwner ⟨11504,by decide⟩) (atomSpan ⟨11504,by decide⟩) (atomLeft ⟨11504,by decide⟩) (atomRight ⟨11504,by decide⟩) := by
  have hs : atomSpan ⟨11504,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11504,by decide⟩ = (⟨7722307,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11504,by decide⟩ = (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11504_0_0j0
  · exact n11504_0_0j1
  · exact n11504_0_0j2
  · exact n11504_0_0j3
  · exact n11504_0_0j4
  · exact n11504_0_0j5
  · exact n11504_0_0j6
  · exact n11504_0_0j7
  · exact n11504_0_0j8
  · exact n11504_0_0j9
  · exact n11504_0_0j10
private theorem n11505_0_0j0 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11505_0_0v (by simp) n11505_0_0t0
private theorem n11505_0_0j1 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11505_0_0v (by simp) n11505_0_0t1
private theorem n11505_0_0j2 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11505_0_0v (by simp) n11505_0_0t2
private theorem n11505_0_0j3 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11505_0_0v (by simp) n11505_0_0t3
private theorem n11505_0_0j5 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11505_0_0v (by simp) n11505_0_0t5
private theorem n11505_0_0j6 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11505_0_0v (fun _ => activeSpan139) n11505_0_0t6
private theorem n11505_0_0j7 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11505_0_0v (by simp) n11505_0_0t7
private theorem n11505_0_0j8 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11505_0_0v (by simp) n11505_0_0t8
private theorem n11505_0_0j9 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11505_0_0v (by simp) n11505_0_0t9
private theorem n11505_0_0j4 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11505_valid endpointValue11506_valid endpointPass11505_4
private theorem n11505_0_0j10 : SpanFeatureComponent (atomOwner ⟨11505,by decide⟩) 139 (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) (⟨3661141,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11505_valid endpointValue11506_valid endpointPass11505_10
theorem atomReplay11505 : Numerics.SpanFeatureBounds (atomOwner ⟨11505,by decide⟩) (atomSpan ⟨11505,by decide⟩) (atomLeft ⟨11505,by decide⟩) (atomRight ⟨11505,by decide⟩) := by
  have hs : atomSpan ⟨11505,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11505,by decide⟩ = (⟨790785371,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11505,by decide⟩ = (⟨3661141,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11505_0_0j0
  · exact n11505_0_0j1
  · exact n11505_0_0j2
  · exact n11505_0_0j3
  · exact n11505_0_0j4
  · exact n11505_0_0j5
  · exact n11505_0_0j6
  · exact n11505_0_0j7
  · exact n11505_0_0j8
  · exact n11505_0_0j9
  · exact n11505_0_0j10
private theorem n11506_0_0j0 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11506_0_0v (by simp) n11506_0_0t0
private theorem n11506_0_0j1 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11506_0_0v (by simp) n11506_0_0t1
private theorem n11506_0_0j2 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11506_0_0v (by simp) n11506_0_0t2
private theorem n11506_0_0j3 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11506_0_0v (by simp) n11506_0_0t3
private theorem n11506_0_0j5 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11506_0_0v (by simp) n11506_0_0t5
private theorem n11506_0_0j6 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11506_0_0v (fun _ => activeSpan139) n11506_0_0t6
private theorem n11506_0_0j7 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11506_0_0v (by simp) n11506_0_0t7
private theorem n11506_0_0j8 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11506_0_0v (by simp) n11506_0_0t8
private theorem n11506_0_0j9 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11506_0_0v (by simp) n11506_0_0t9
private theorem n11506_0_0j4 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11506_valid endpointValue11507_valid endpointPass11506_4
private theorem n11506_0_0j10 : SpanFeatureComponent (atomOwner ⟨11506,by decide⟩) 139 (⟨3661141,5242880,by decide,by decide⟩ : ℚ) (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11506_valid endpointValue11507_valid endpointPass11506_10
theorem atomReplay11506 : Numerics.SpanFeatureBounds (atomOwner ⟨11506,by decide⟩) (atomSpan ⟨11506,by decide⟩) (atomLeft ⟨11506,by decide⟩) (atomRight ⟨11506,by decide⟩) := by
  have hs : atomSpan ⟨11506,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11506,by decide⟩ = (⟨3661141,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11506,by decide⟩ = (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11506_0_0j0
  · exact n11506_0_0j1
  · exact n11506_0_0j2
  · exact n11506_0_0j3
  · exact n11506_0_0j4
  · exact n11506_0_0j5
  · exact n11506_0_0j6
  · exact n11506_0_0j7
  · exact n11506_0_0j8
  · exact n11506_0_0j9
  · exact n11506_0_0j10
private theorem n11507_0_0j0 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11507_0_0v (by simp) n11507_0_0t0
private theorem n11507_0_0j1 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11507_0_0v (by simp) n11507_0_0t1
private theorem n11507_0_0j2 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11507_0_0v (by simp) n11507_0_0t2
private theorem n11507_0_0j3 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11507_0_0v (by simp) n11507_0_0t3
private theorem n11507_0_0j5 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11507_0_0v (by simp) n11507_0_0t5
private theorem n11507_0_0j6 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11507_0_0v (fun _ => activeSpan139) n11507_0_0t6
private theorem n11507_0_0j7 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11507_0_0v (by simp) n11507_0_0t7
private theorem n11507_0_0j8 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11507_0_0v (by simp) n11507_0_0t8
private theorem n11507_0_0j9 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11507_0_0v (by simp) n11507_0_0t9
private theorem n11507_0_0j4 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11507_valid endpointValue11508_valid endpointPass11507_4
private theorem n11507_0_0j10 : SpanFeatureComponent (atomOwner ⟨11507,by decide⟩) 139 (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) (⟨61785037,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11507_valid endpointValue11508_valid endpointPass11507_10
theorem atomReplay11507 : Numerics.SpanFeatureBounds (atomOwner ⟨11507,by decide⟩) (atomSpan ⟨11507,by decide⟩) (atomLeft ⟨11507,by decide⟩) (atomRight ⟨11507,by decide⟩) := by
  have hs : atomSpan ⟨11507,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11507,by decide⟩ = (⟨3954137453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11507,by decide⟩ = (⟨61785037,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11507_0_0j0
  · exact n11507_0_0j1
  · exact n11507_0_0j2
  · exact n11507_0_0j3
  · exact n11507_0_0j4
  · exact n11507_0_0j5
  · exact n11507_0_0j6
  · exact n11507_0_0j7
  · exact n11507_0_0j8
  · exact n11507_0_0j9
  · exact n11507_0_0j10
private theorem n11508_0_0j0 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11508_0_0v (by simp) n11508_0_0t0
private theorem n11508_0_0j1 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11508_0_0v (by simp) n11508_0_0t1
private theorem n11508_0_0j2 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11508_0_0v (by simp) n11508_0_0t2
private theorem n11508_0_0j3 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11508_0_0v (by simp) n11508_0_0t3
private theorem n11508_0_0j5 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11508_0_0v (by simp) n11508_0_0t5
private theorem n11508_0_0j6 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11508_0_0v (fun _ => activeSpan139) n11508_0_0t6
private theorem n11508_0_0j7 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11508_0_0v (by simp) n11508_0_0t7
private theorem n11508_0_0j8 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11508_0_0v (by simp) n11508_0_0t8
private theorem n11508_0_0j9 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11508_0_0v (by simp) n11508_0_0t9
private theorem n11508_0_0j4 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11508_valid endpointValue11509_valid endpointPass11508_4
private theorem n11508_0_0j10 : SpanFeatureComponent (atomOwner ⟨11508,by decide⟩) 139 (⟨61785037,88473600,by decide,by decide⟩ : ℚ) (⟨146457297,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11508_valid endpointValue11509_valid endpointPass11508_10
theorem atomReplay11508 : Numerics.SpanFeatureBounds (atomOwner ⟨11508,by decide⟩) (atomSpan ⟨11508,by decide⟩) (atomLeft ⟨11508,by decide⟩) (atomRight ⟨11508,by decide⟩) := by
  have hs : atomSpan ⟨11508,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11508,by decide⟩ = (⟨61785037,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11508,by decide⟩ = (⟨146457297,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11508_0_0j0
  · exact n11508_0_0j1
  · exact n11508_0_0j2
  · exact n11508_0_0j3
  · exact n11508_0_0j4
  · exact n11508_0_0j5
  · exact n11508_0_0j6
  · exact n11508_0_0j7
  · exact n11508_0_0j8
  · exact n11508_0_0j9
  · exact n11508_0_0j10
private theorem n11509_0_0j0 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11509_0_0v (by simp) n11509_0_0t0
private theorem n11509_0_0j1 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11509_0_0v (by simp) n11509_0_0t1
private theorem n11509_0_0j2 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11509_0_0v (by simp) n11509_0_0t2
private theorem n11509_0_0j3 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11509_0_0v (by simp) n11509_0_0t3
private theorem n11509_0_0j5 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11509_0_0v (by simp) n11509_0_0t5
private theorem n11509_0_0j6 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11509_0_0v (fun _ => activeSpan139) n11509_0_0t6
private theorem n11509_0_0j7 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11509_0_0v (by simp) n11509_0_0t7
private theorem n11509_0_0j8 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11509_0_0v (by simp) n11509_0_0t8
private theorem n11509_0_0j9 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11509_0_0v (by simp) n11509_0_0t9
private theorem n11509_0_0j4 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11509_valid endpointValue11510_valid endpointPass11509_4
private theorem n11509_0_0j10 : SpanFeatureComponent (atomOwner ⟨11509,by decide⟩) 139 (⟨146457297,209715200,by decide,by decide⟩ : ℚ) (⟨19772257,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11509_valid endpointValue11510_valid endpointPass11509_10
theorem atomReplay11509 : Numerics.SpanFeatureBounds (atomOwner ⟨11509,by decide⟩) (atomSpan ⟨11509,by decide⟩) (atomLeft ⟨11509,by decide⟩) (atomRight ⟨11509,by decide⟩) := by
  have hs : atomSpan ⟨11509,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11509,by decide⟩ = (⟨146457297,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11509,by decide⟩ = (⟨19772257,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11509_0_0j0
  · exact n11509_0_0j1
  · exact n11509_0_0j2
  · exact n11509_0_0j3
  · exact n11509_0_0j4
  · exact n11509_0_0j5
  · exact n11509_0_0j6
  · exact n11509_0_0j7
  · exact n11509_0_0j8
  · exact n11509_0_0j9
  · exact n11509_0_0j10
private theorem n11510_0_0j0 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11510_0_0v (by simp) n11510_0_0t0
private theorem n11510_0_0j1 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11510_0_0v (by simp) n11510_0_0t1
private theorem n11510_0_0j2 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11510_0_0v (by simp) n11510_0_0t2
private theorem n11510_0_0j3 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11510_0_0v (by simp) n11510_0_0t3
private theorem n11510_0_0j5 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11510_0_0v (by simp) n11510_0_0t5
private theorem n11510_0_0j6 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11510_0_0v (fun _ => activeSpan139) n11510_0_0t6
private theorem n11510_0_0j7 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11510_0_0v (by simp) n11510_0_0t7
private theorem n11510_0_0j8 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11510_0_0v (by simp) n11510_0_0t8
private theorem n11510_0_0j9 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11510_0_0v (by simp) n11510_0_0t9
private theorem n11510_0_0j4 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11510_valid endpointValue11511_valid endpointPass11510_4
private theorem n11510_0_0j10 : SpanFeatureComponent (atomOwner ⟨11510,by decide⟩) 139 (⟨19772257,28311552,by decide,by decide⟩ : ℚ) (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11510_valid endpointValue11511_valid endpointPass11510_10
theorem atomReplay11510 : Numerics.SpanFeatureBounds (atomOwner ⟨11510,by decide⟩) (atomSpan ⟨11510,by decide⟩) (atomLeft ⟨11510,by decide⟩) (atomRight ⟨11510,by decide⟩) := by
  have hs : atomSpan ⟨11510,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11510,by decide⟩ = (⟨19772257,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11510,by decide⟩ = (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11510_0_0j0
  · exact n11510_0_0j1
  · exact n11510_0_0j2
  · exact n11510_0_0j3
  · exact n11510_0_0j4
  · exact n11510_0_0j5
  · exact n11510_0_0j6
  · exact n11510_0_0j7
  · exact n11510_0_0j8
  · exact n11510_0_0j9
  · exact n11510_0_0j10
private theorem n11511_0_0j0 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11511_0_0v (by simp) n11511_0_0t0
private theorem n11511_0_0j1 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11511_0_0v (by simp) n11511_0_0t1
private theorem n11511_0_0j2 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11511_0_0v (by simp) n11511_0_0t2
private theorem n11511_0_0j3 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11511_0_0v (by simp) n11511_0_0t3
private theorem n11511_0_0j5 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11511_0_0v (by simp) n11511_0_0t5
private theorem n11511_0_0j6 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11511_0_0v (fun _ => activeSpan139) n11511_0_0t6
private theorem n11511_0_0j7 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11511_0_0v (by simp) n11511_0_0t7
private theorem n11511_0_0j8 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11511_0_0v (by simp) n11511_0_0t8
private theorem n11511_0_0j9 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11511_0_0v (by simp) n11511_0_0t9
private theorem n11511_0_0j4 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11511_valid endpointValue11512_valid endpointPass11511_4
private theorem n11511_0_0j10 : SpanFeatureComponent (atomOwner ⟨11511,by decide⟩) 139 (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) (⟨35759,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11511_valid endpointValue11512_valid endpointPass11511_10
theorem atomReplay11511 : Numerics.SpanFeatureBounds (atomOwner ⟨11511,by decide⟩) (atomSpan ⟨11511,by decide⟩) (atomLeft ⟨11511,by decide⟩) (atomRight ⟨11511,by decide⟩) := by
  have hs : atomSpan ⟨11511,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11511,by decide⟩ = (⟨790911101,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11511,by decide⟩ = (⟨35759,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11511_0_0j0
  · exact n11511_0_0j1
  · exact n11511_0_0j2
  · exact n11511_0_0j3
  · exact n11511_0_0j4
  · exact n11511_0_0j5
  · exact n11511_0_0j6
  · exact n11511_0_0j7
  · exact n11511_0_0j8
  · exact n11511_0_0j9
  · exact n11511_0_0j10
private theorem n11512_0_0j0 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11512_0_0v (by simp) n11512_0_0t0
private theorem n11512_0_0j1 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11512_0_0v (by simp) n11512_0_0t1
private theorem n11512_0_0j2 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11512_0_0v (by simp) n11512_0_0t2
private theorem n11512_0_0j3 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11512_0_0v (by simp) n11512_0_0t3
private theorem n11512_0_0j5 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11512_0_0v (by simp) n11512_0_0t5
private theorem n11512_0_0j6 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11512_0_0v (fun _ => activeSpan139) n11512_0_0t6
private theorem n11512_0_0j7 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11512_0_0v (by simp) n11512_0_0t7
private theorem n11512_0_0j8 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11512_0_0v (by simp) n11512_0_0t8
private theorem n11512_0_0j9 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11512_0_0v (by simp) n11512_0_0t9
private theorem n11512_0_0j4 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11512_valid endpointValue11513_valid endpointPass11512_4
private theorem n11512_0_0j10 : SpanFeatureComponent (atomOwner ⟨11512,by decide⟩) 139 (⟨35759,51200,by decide,by decide⟩ : ℚ) (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11512_valid endpointValue11513_valid endpointPass11512_10
theorem atomReplay11512 : Numerics.SpanFeatureBounds (atomOwner ⟨11512,by decide⟩) (atomSpan ⟨11512,by decide⟩) (atomLeft ⟨11512,by decide⟩) (atomRight ⟨11512,by decide⟩) := by
  have hs : atomSpan ⟨11512,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11512,by decide⟩ = (⟨35759,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11512,by decide⟩ = (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11512_0_0j0
  · exact n11512_0_0j1
  · exact n11512_0_0j2
  · exact n11512_0_0j3
  · exact n11512_0_0j4
  · exact n11512_0_0j5
  · exact n11512_0_0j6
  · exact n11512_0_0j7
  · exact n11512_0_0j8
  · exact n11512_0_0j9
  · exact n11512_0_0j10
private theorem n11513_0_0j0 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11513_0_0v (by simp) n11513_0_0t0
private theorem n11513_0_0j1 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11513_0_0v (by simp) n11513_0_0t1
private theorem n11513_0_0j2 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11513_0_0v (by simp) n11513_0_0t2
private theorem n11513_0_0j3 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11513_0_0v (by simp) n11513_0_0t3
private theorem n11513_0_0j5 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11513_0_0v (by simp) n11513_0_0t5
private theorem n11513_0_0j6 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11513_0_0v (fun _ => activeSpan139) n11513_0_0t6
private theorem n11513_0_0j7 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11513_0_0v (by simp) n11513_0_0t7
private theorem n11513_0_0j8 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11513_0_0v (by simp) n11513_0_0t8
private theorem n11513_0_0j9 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11513_0_0v (by simp) n11513_0_0t9
private theorem n11513_0_0j4 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11513_valid endpointValue11514_valid endpointPass11513_4
private theorem n11513_0_0j10 : SpanFeatureComponent (atomOwner ⟨11513,by decide⟩) 139 (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) (⟨494358263,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11513_valid endpointValue11514_valid endpointPass11513_10
theorem atomReplay11513 : Numerics.SpanFeatureBounds (atomOwner ⟨11513,by decide⟩) (atomSpan ⟨11513,by decide⟩) (atomLeft ⟨11513,by decide⟩) (atomRight ⟨11513,by decide⟩) := by
  have hs : atomSpan ⟨11513,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11513,by decide⟩ = (⟨3954762863,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11513,by decide⟩ = (⟨494358263,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11513_0_0j0
  · exact n11513_0_0j1
  · exact n11513_0_0j2
  · exact n11513_0_0j3
  · exact n11513_0_0j4
  · exact n11513_0_0j5
  · exact n11513_0_0j6
  · exact n11513_0_0j7
  · exact n11513_0_0j8
  · exact n11513_0_0j9
  · exact n11513_0_0j10
private theorem n11514_0_0j0 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11514_0_0v (by simp) n11514_0_0t0
private theorem n11514_0_0j1 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11514_0_0v (by simp) n11514_0_0t1
private theorem n11514_0_0j2 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11514_0_0v (by simp) n11514_0_0t2
private theorem n11514_0_0j3 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11514_0_0v (by simp) n11514_0_0t3
private theorem n11514_0_0j5 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11514_0_0v (by simp) n11514_0_0t5
private theorem n11514_0_0j6 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11514_0_0v (fun _ => activeSpan139) n11514_0_0t6
private theorem n11514_0_0j7 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11514_0_0v (by simp) n11514_0_0t7
private theorem n11514_0_0j8 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11514_0_0v (by simp) n11514_0_0t8
private theorem n11514_0_0j9 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11514_0_0v (by simp) n11514_0_0t9
private theorem n11514_0_0j4 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11514_valid endpointValue11515_valid endpointPass11514_4
private theorem n11514_0_0j10 : SpanFeatureComponent (atomOwner ⟨11514,by decide⟩) 139 (⟨494358263,707788800,by decide,by decide⟩ : ℚ) (⟨29296067,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11514_valid endpointValue11515_valid endpointPass11514_10
theorem atomReplay11514 : Numerics.SpanFeatureBounds (atomOwner ⟨11514,by decide⟩) (atomSpan ⟨11514,by decide⟩) (atomLeft ⟨11514,by decide⟩) (atomRight ⟨11514,by decide⟩) := by
  have hs : atomSpan ⟨11514,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11514,by decide⟩ = (⟨494358263,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11514,by decide⟩ = (⟨29296067,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11514_0_0j0
  · exact n11514_0_0j1
  · exact n11514_0_0j2
  · exact n11514_0_0j3
  · exact n11514_0_0j4
  · exact n11514_0_0j5
  · exact n11514_0_0j6
  · exact n11514_0_0j7
  · exact n11514_0_0j8
  · exact n11514_0_0j9
  · exact n11514_0_0j10
private theorem n11515_0_0j0 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11515_0_0v (by simp) n11515_0_0t0
private theorem n11515_0_0j1 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11515_0_0v (by simp) n11515_0_0t1
private theorem n11515_0_0j2 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11515_0_0v (by simp) n11515_0_0t2
private theorem n11515_0_0j3 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11515_0_0v (by simp) n11515_0_0t3
private theorem n11515_0_0j5 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11515_0_0v (by simp) n11515_0_0t5
private theorem n11515_0_0j6 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11515_0_0v (fun _ => activeSpan139) n11515_0_0t6
private theorem n11515_0_0j7 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11515_0_0v (by simp) n11515_0_0t7
private theorem n11515_0_0j8 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11515_0_0v (by simp) n11515_0_0t8
private theorem n11515_0_0j9 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11515_0_0v (by simp) n11515_0_0t9
private theorem n11515_0_0j4 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11515_valid endpointValue11516_valid endpointPass11515_4
private theorem n11515_0_0j10 : SpanFeatureComponent (atomOwner ⟨11515,by decide⟩) 139 (⟨29296067,41943040,by decide,by decide⟩ : ℚ) (⟨12359599,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11515_valid endpointValue11516_valid endpointPass11515_10
theorem atomReplay11515 : Numerics.SpanFeatureBounds (atomOwner ⟨11515,by decide⟩) (atomSpan ⟨11515,by decide⟩) (atomLeft ⟨11515,by decide⟩) (atomRight ⟨11515,by decide⟩) := by
  have hs : atomSpan ⟨11515,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11515,by decide⟩ = (⟨29296067,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11515,by decide⟩ = (⟨12359599,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11515_0_0j0
  · exact n11515_0_0j1
  · exact n11515_0_0j2
  · exact n11515_0_0j3
  · exact n11515_0_0j4
  · exact n11515_0_0j5
  · exact n11515_0_0j6
  · exact n11515_0_0j7
  · exact n11515_0_0j8
  · exact n11515_0_0j9
  · exact n11515_0_0j10
private theorem n11516_0_0j0 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11516_0_0v (by simp) n11516_0_0t0
private theorem n11516_0_0j1 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11516_0_0v (by simp) n11516_0_0t1
private theorem n11516_0_0j2 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11516_0_0v (by simp) n11516_0_0t2
private theorem n11516_0_0j3 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11516_0_0v (by simp) n11516_0_0t3
private theorem n11516_0_0j5 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11516_0_0v (by simp) n11516_0_0t5
private theorem n11516_0_0j6 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11516_0_0v (fun _ => activeSpan139) n11516_0_0t6
private theorem n11516_0_0j7 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11516_0_0v (by simp) n11516_0_0t7
private theorem n11516_0_0j8 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11516_0_0v (by simp) n11516_0_0t8
private theorem n11516_0_0j9 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11516_0_0v (by simp) n11516_0_0t9
private theorem n11516_0_0j4 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11516_valid endpointValue11517_valid endpointPass11516_4
private theorem n11516_0_0j10 : SpanFeatureComponent (atomOwner ⟨11516,by decide⟩) 139 (⟨12359599,17694720,by decide,by decide⟩ : ℚ) (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11516_valid endpointValue11517_valid endpointPass11516_10
theorem atomReplay11516 : Numerics.SpanFeatureBounds (atomOwner ⟨11516,by decide⟩) (atomSpan ⟨11516,by decide⟩) (atomLeft ⟨11516,by decide⟩) (atomRight ⟨11516,by decide⟩) := by
  have hs : atomSpan ⟨11516,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11516,by decide⟩ = (⟨12359599,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11516,by decide⟩ = (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11516_0_0j0
  · exact n11516_0_0j1
  · exact n11516_0_0j2
  · exact n11516_0_0j3
  · exact n11516_0_0j4
  · exact n11516_0_0j5
  · exact n11516_0_0j6
  · exact n11516_0_0j7
  · exact n11516_0_0j8
  · exact n11516_0_0j9
  · exact n11516_0_0j10
private theorem n11517_0_0j0 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11517_0_0v (by simp) n11517_0_0t0
private theorem n11517_0_0j1 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11517_0_0v (by simp) n11517_0_0t1
private theorem n11517_0_0j2 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11517_0_0v (by simp) n11517_0_0t2
private theorem n11517_0_0j3 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11517_0_0v (by simp) n11517_0_0t3
private theorem n11517_0_0j5 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11517_0_0v (by simp) n11517_0_0t5
private theorem n11517_0_0j6 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11517_0_0v (fun _ => activeSpan139) n11517_0_0t6
private theorem n11517_0_0j7 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11517_0_0v (by simp) n11517_0_0t7
private theorem n11517_0_0j8 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11517_0_0v (by simp) n11517_0_0t8
private theorem n11517_0_0j9 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11517_0_0v (by simp) n11517_0_0t9
private theorem n11517_0_0j4 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11517_valid endpointValue11518_valid endpointPass11517_4
private theorem n11517_0_0j10 : SpanFeatureComponent (atomOwner ⟨11517,by decide⟩) 139 (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) (⟨18311463,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11517_valid endpointValue11518_valid endpointPass11517_10
theorem atomReplay11517 : Numerics.SpanFeatureBounds (atomOwner ⟨11517,by decide⟩) (atomSpan ⟨11517,by decide⟩) (atomLeft ⟨11517,by decide⟩) (atomRight ⟨11517,by decide⟩) := by
  have hs : atomSpan ⟨11517,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11517,by decide⟩ = (⟨3955174003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11517,by decide⟩ = (⟨18311463,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11517_0_0j0
  · exact n11517_0_0j1
  · exact n11517_0_0j2
  · exact n11517_0_0j3
  · exact n11517_0_0j4
  · exact n11517_0_0j5
  · exact n11517_0_0j6
  · exact n11517_0_0j7
  · exact n11517_0_0j8
  · exact n11517_0_0j9
  · exact n11517_0_0j10
private theorem n11518_0_0j0 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11518_0_0v (by simp) n11518_0_0t0
private theorem n11518_0_0j1 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11518_0_0v (by simp) n11518_0_0t1
private theorem n11518_0_0j2 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11518_0_0v (by simp) n11518_0_0t2
private theorem n11518_0_0j3 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11518_0_0v (by simp) n11518_0_0t3
private theorem n11518_0_0j5 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11518_0_0v (by simp) n11518_0_0t5
private theorem n11518_0_0j6 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11518_0_0v (fun _ => activeSpan139) n11518_0_0t6
private theorem n11518_0_0j7 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11518_0_0v (by simp) n11518_0_0t7
private theorem n11518_0_0j8 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11518_0_0v (by simp) n11518_0_0t8
private theorem n11518_0_0j9 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11518_0_0v (by simp) n11518_0_0t9
private theorem n11518_0_0j4 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11518_valid endpointValue11519_valid endpointPass11518_4
private theorem n11518_0_0j10 : SpanFeatureComponent (atomOwner ⟨11518,by decide⟩) 139 (⟨18311463,26214400,by decide,by decide⟩ : ℚ) (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11518_valid endpointValue11519_valid endpointPass11518_10
theorem atomReplay11518 : Numerics.SpanFeatureBounds (atomOwner ⟨11518,by decide⟩) (atomSpan ⟨11518,by decide⟩) (atomLeft ⟨11518,by decide⟩) (atomRight ⟨11518,by decide⟩) := by
  have hs : atomSpan ⟨11518,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11518,by decide⟩ = (⟨18311463,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11518,by decide⟩ = (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11518_0_0j0
  · exact n11518_0_0j1
  · exact n11518_0_0j2
  · exact n11518_0_0j3
  · exact n11518_0_0j4
  · exact n11518_0_0j5
  · exact n11518_0_0j6
  · exact n11518_0_0j7
  · exact n11518_0_0j8
  · exact n11518_0_0j9
  · exact n11518_0_0j10
private theorem n11519_0_0j0 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11519_0_0v (by simp) n11519_0_0t0
private theorem n11519_0_0j1 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11519_0_0v (by simp) n11519_0_0t1
private theorem n11519_0_0j2 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11519_0_0v (by simp) n11519_0_0t2
private theorem n11519_0_0j3 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11519_0_0v (by simp) n11519_0_0t3
private theorem n11519_0_0j5 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11519_0_0v (by simp) n11519_0_0t5
private theorem n11519_0_0j6 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11519_0_0v (fun _ => activeSpan139) n11519_0_0t6
private theorem n11519_0_0j7 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11519_0_0v (by simp) n11519_0_0t7
private theorem n11519_0_0j8 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11519_0_0v (by simp) n11519_0_0t8
private theorem n11519_0_0j9 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11519_0_0v (by simp) n11519_0_0t9
private theorem n11519_0_0j4 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11519_valid endpointValue11520_valid endpointPass11519_4
private theorem n11519_0_0j10 : SpanFeatureComponent (atomOwner ⟨11519,by decide⟩) 139 (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) (⟨1545109,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11519_valid endpointValue11520_valid endpointPass11519_10
theorem atomReplay11519 : Numerics.SpanFeatureBounds (atomOwner ⟨11519,by decide⟩) (atomSpan ⟨11519,by decide⟩) (atomLeft ⟨11519,by decide⟩) (atomRight ⟨11519,by decide⟩) := by
  have hs : atomSpan ⟨11519,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11519,by decide⟩ = (⟨3955377689,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11519,by decide⟩ = (⟨1545109,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11519_0_0j0
  · exact n11519_0_0j1
  · exact n11519_0_0j2
  · exact n11519_0_0j3
  · exact n11519_0_0j4
  · exact n11519_0_0j5
  · exact n11519_0_0j6
  · exact n11519_0_0j7
  · exact n11519_0_0j8
  · exact n11519_0_0j9
  · exact n11519_0_0j10

theorem replayPart359 : CoversIndices AtomReplayed 11488 11520 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11488 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11488
  · intro h
    exact atomReplay11489
  · intro h
    exact atomReplay11490
  · intro h
    exact atomReplay11491
  · intro h
    exact atomReplay11492
  · intro h
    exact atomReplay11493
  · intro h
    exact atomReplay11494
  · intro h
    exact atomReplay11495
  · intro h
    exact atomReplay11496
  · intro h
    exact atomReplay11497
  · intro h
    exact atomReplay11498
  · intro h
    exact atomReplay11499
  · intro h
    exact atomReplay11500
  · intro h
    exact atomReplay11501
  · intro h
    exact atomReplay11502
  · intro h
    exact atomReplay11503
  · intro h
    exact atomReplay11504
  · intro h
    exact atomReplay11505
  · intro h
    exact atomReplay11506
  · intro h
    exact atomReplay11507
  · intro h
    exact atomReplay11508
  · intro h
    exact atomReplay11509
  · intro h
    exact atomReplay11510
  · intro h
    exact atomReplay11511
  · intro h
    exact atomReplay11512
  · intro h
    exact atomReplay11513
  · intro h
    exact atomReplay11514
  · intro h
    exact atomReplay11515
  · intro h
    exact atomReplay11516
  · intro h
    exact atomReplay11517
  · intro h
    exact atomReplay11518
  · intro h
    exact atomReplay11519
end Frankl.CertificateFeature
