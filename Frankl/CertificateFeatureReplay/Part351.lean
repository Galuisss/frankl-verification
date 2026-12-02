import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part351
import Frankl.CertificateFeatureReplay.Part349
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11232_0_0j0 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11232_0_0v (by simp) n11232_0_0t0
private theorem n11232_0_0j1 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11232_0_0v (by simp) n11232_0_0t1
private theorem n11232_0_0j2 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11232_0_0v (by simp) n11232_0_0t2
private theorem n11232_0_0j3 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11232_0_0v (by simp) n11232_0_0t3
private theorem n11232_0_0j5 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11232_0_0v (by simp) n11232_0_0t5
private theorem n11232_0_0j6 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11232_0_0v (fun _ => activeSpan139) n11232_0_0t6
private theorem n11232_0_0j7 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11232_0_0v (by simp) n11232_0_0t7
private theorem n11232_0_0j8 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11232_0_0v (by simp) n11232_0_0t8
private theorem n11232_0_0j9 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11232_0_0v (by simp) n11232_0_0t9
private theorem n11232_0_0j4 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11232_valid endpointValue11233_valid endpointPass11232_4
private theorem n11232_0_0j10 : SpanFeatureComponent (atomOwner ⟨11232,by decide⟩) 139 (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) (⟨12305171,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11232_valid endpointValue11233_valid endpointPass11232_10
theorem atomReplay11232 : Numerics.SpanFeatureBounds (atomOwner ⟨11232,by decide⟩) (atomSpan ⟨11232,by decide⟩) (atomLeft ⟨11232,by decide⟩) (atomRight ⟨11232,by decide⟩) := by
  have hs : atomSpan ⟨11232,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11232,by decide⟩ = (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11232,by decide⟩ = (⟨12305171,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11232_0_0j0
  · exact n11232_0_0j1
  · exact n11232_0_0j2
  · exact n11232_0_0j3
  · exact n11232_0_0j4
  · exact n11232_0_0j5
  · exact n11232_0_0j6
  · exact n11232_0_0j7
  · exact n11232_0_0j8
  · exact n11232_0_0j9
  · exact n11232_0_0j10
private theorem n11233_0_0j0 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11233_0_0v (by simp) n11233_0_0t0
private theorem n11233_0_0j1 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11233_0_0v (by simp) n11233_0_0t1
private theorem n11233_0_0j2 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11233_0_0v (by simp) n11233_0_0t2
private theorem n11233_0_0j3 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11233_0_0v (by simp) n11233_0_0t3
private theorem n11233_0_0j5 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11233_0_0v (by simp) n11233_0_0t5
private theorem n11233_0_0j6 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11233_0_0v (fun _ => activeSpan139) n11233_0_0t6
private theorem n11233_0_0j7 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11233_0_0v (by simp) n11233_0_0t7
private theorem n11233_0_0j8 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11233_0_0v (by simp) n11233_0_0t8
private theorem n11233_0_0j9 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11233_0_0v (by simp) n11233_0_0t9
private theorem n11233_0_0j4 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11233_valid endpointValue11234_valid endpointPass11233_4
private theorem n11233_0_0j10 : SpanFeatureComponent (atomOwner ⟨11233,by decide⟩) 139 (⟨12305171,17694720,by decide,by decide⟩ : ℚ) (⟨29168293,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11233_valid endpointValue11234_valid endpointPass11233_10
theorem atomReplay11233 : Numerics.SpanFeatureBounds (atomOwner ⟨11233,by decide⟩) (atomSpan ⟨11233,by decide⟩) (atomLeft ⟨11233,by decide⟩) (atomRight ⟨11233,by decide⟩) := by
  have hs : atomSpan ⟨11233,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11233,by decide⟩ = (⟨12305171,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11233,by decide⟩ = (⟨29168293,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11233_0_0j0
  · exact n11233_0_0j1
  · exact n11233_0_0j2
  · exact n11233_0_0j3
  · exact n11233_0_0j4
  · exact n11233_0_0j5
  · exact n11233_0_0j6
  · exact n11233_0_0j7
  · exact n11233_0_0j8
  · exact n11233_0_0j9
  · exact n11233_0_0j10
private theorem n11234_0_0j0 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11234_0_0v (by simp) n11234_0_0t0
private theorem n11234_0_0j1 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11234_0_0v (by simp) n11234_0_0t1
private theorem n11234_0_0j2 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11234_0_0v (by simp) n11234_0_0t2
private theorem n11234_0_0j3 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11234_0_0v (by simp) n11234_0_0t3
private theorem n11234_0_0j5 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11234_0_0v (by simp) n11234_0_0t5
private theorem n11234_0_0j6 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11234_0_0v (fun _ => activeSpan139) n11234_0_0t6
private theorem n11234_0_0j7 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11234_0_0v (by simp) n11234_0_0t7
private theorem n11234_0_0j8 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11234_0_0v (by simp) n11234_0_0t8
private theorem n11234_0_0j9 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11234_0_0v (by simp) n11234_0_0t9
private theorem n11234_0_0j4 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11234_valid endpointValue11235_valid endpointPass11234_4
private theorem n11234_0_0j10 : SpanFeatureComponent (atomOwner ⟨11234,by decide⟩) 139 (⟨29168293,41943040,by decide,by decide⟩ : ℚ) (⟨492223141,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11234_valid endpointValue11235_valid endpointPass11234_10
theorem atomReplay11234 : Numerics.SpanFeatureBounds (atomOwner ⟨11234,by decide⟩) (atomSpan ⟨11234,by decide⟩) (atomLeft ⟨11234,by decide⟩) (atomRight ⟨11234,by decide⟩) := by
  have hs : atomSpan ⟨11234,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11234,by decide⟩ = (⟨29168293,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11234,by decide⟩ = (⟨492223141,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11234_0_0j0
  · exact n11234_0_0j1
  · exact n11234_0_0j2
  · exact n11234_0_0j3
  · exact n11234_0_0j4
  · exact n11234_0_0j5
  · exact n11234_0_0j6
  · exact n11234_0_0j7
  · exact n11234_0_0j8
  · exact n11234_0_0j9
  · exact n11234_0_0j10
private theorem n11235_0_0j0 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11235_0_0v (by simp) n11235_0_0t0
private theorem n11235_0_0j1 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11235_0_0v (by simp) n11235_0_0t1
private theorem n11235_0_0j2 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11235_0_0v (by simp) n11235_0_0t2
private theorem n11235_0_0j3 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11235_0_0v (by simp) n11235_0_0t3
private theorem n11235_0_0j5 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11235_0_0v (by simp) n11235_0_0t5
private theorem n11235_0_0j6 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11235_0_0v (fun _ => activeSpan139) n11235_0_0t6
private theorem n11235_0_0j7 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11235_0_0v (by simp) n11235_0_0t7
private theorem n11235_0_0j8 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11235_0_0v (by simp) n11235_0_0t8
private theorem n11235_0_0j9 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11235_0_0v (by simp) n11235_0_0t9
private theorem n11235_0_0j4 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11235_valid endpointValue11236_valid endpointPass11235_4
private theorem n11235_0_0j10 : SpanFeatureComponent (atomOwner ⟨11235,by decide⟩) 139 (⟨492223141,707788800,by decide,by decide⟩ : ℚ) (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11235_valid endpointValue11236_valid endpointPass11235_10
theorem atomReplay11235 : Numerics.SpanFeatureBounds (atomOwner ⟨11235,by decide⟩) (atomSpan ⟨11235,by decide⟩) (atomLeft ⟨11235,by decide⟩) (atomRight ⟨11235,by decide⟩) := by
  have hs : atomSpan ⟨11235,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11235,by decide⟩ = (⟨492223141,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11235,by decide⟩ = (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11235_0_0j0
  · exact n11235_0_0j1
  · exact n11235_0_0j2
  · exact n11235_0_0j3
  · exact n11235_0_0j4
  · exact n11235_0_0j5
  · exact n11235_0_0j6
  · exact n11235_0_0j7
  · exact n11235_0_0j8
  · exact n11235_0_0j9
  · exact n11235_0_0j10
private theorem n11236_0_0j0 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11236_0_0v (by simp) n11236_0_0t0
private theorem n11236_0_0j1 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11236_0_0v (by simp) n11236_0_0t1
private theorem n11236_0_0j2 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11236_0_0v (by simp) n11236_0_0t2
private theorem n11236_0_0j3 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11236_0_0v (by simp) n11236_0_0t3
private theorem n11236_0_0j5 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11236_0_0v (by simp) n11236_0_0t5
private theorem n11236_0_0j6 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11236_0_0v (fun _ => activeSpan139) n11236_0_0t6
private theorem n11236_0_0j7 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11236_0_0v (by simp) n11236_0_0t7
private theorem n11236_0_0j8 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11236_0_0v (by simp) n11236_0_0t8
private theorem n11236_0_0j9 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11236_0_0v (by simp) n11236_0_0t9
private theorem n11236_0_0j4 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11236_valid endpointValue11237_valid endpointPass11236_4
private theorem n11236_0_0j10 : SpanFeatureComponent (atomOwner ⟨11236,by decide⟩) 139 (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) (⟨284861,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11236_valid endpointValue11237_valid endpointPass11236_10
theorem atomReplay11236 : Numerics.SpanFeatureBounds (atomOwner ⟨11236,by decide⟩) (atomSpan ⟨11236,by decide⟩) (atomLeft ⟨11236,by decide⟩) (atomRight ⟨11236,by decide⟩) := by
  have hs : atomSpan ⟨11236,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11236,by decide⟩ = (⟨3937851433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11236,by decide⟩ = (⟨284861,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11236_0_0j0
  · exact n11236_0_0j1
  · exact n11236_0_0j2
  · exact n11236_0_0j3
  · exact n11236_0_0j4
  · exact n11236_0_0j5
  · exact n11236_0_0j6
  · exact n11236_0_0j7
  · exact n11236_0_0j8
  · exact n11236_0_0j9
  · exact n11236_0_0j10
private theorem n11237_0_0j0 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11237_0_0v (by simp) n11237_0_0t0
private theorem n11237_0_0j1 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11237_0_0v (by simp) n11237_0_0t1
private theorem n11237_0_0j2 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11237_0_0v (by simp) n11237_0_0t2
private theorem n11237_0_0j3 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11237_0_0v (by simp) n11237_0_0t3
private theorem n11237_0_0j5 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11237_0_0v (by simp) n11237_0_0t5
private theorem n11237_0_0j6 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11237_0_0v (fun _ => activeSpan139) n11237_0_0t6
private theorem n11237_0_0j7 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11237_0_0v (by simp) n11237_0_0t7
private theorem n11237_0_0j8 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11237_0_0v (by simp) n11237_0_0t8
private theorem n11237_0_0j9 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11237_0_0v (by simp) n11237_0_0t9
private theorem n11237_0_0j4 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11237_valid endpointValue11238_valid endpointPass11237_4
private theorem n11237_0_0j10 : SpanFeatureComponent (atomOwner ⟨11237,by decide⟩) 139 (⟨284861,409600,by decide,by decide⟩ : ℚ) (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11237_valid endpointValue11238_valid endpointPass11237_10
theorem atomReplay11237 : Numerics.SpanFeatureBounds (atomOwner ⟨11237,by decide⟩) (atomSpan ⟨11237,by decide⟩) (atomLeft ⟨11237,by decide⟩) (atomRight ⟨11237,by decide⟩) := by
  have hs : atomSpan ⟨11237,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11237,by decide⟩ = (⟨284861,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11237,by decide⟩ = (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11237_0_0j0
  · exact n11237_0_0j1
  · exact n11237_0_0j2
  · exact n11237_0_0j3
  · exact n11237_0_0j4
  · exact n11237_0_0j5
  · exact n11237_0_0j6
  · exact n11237_0_0j7
  · exact n11237_0_0j8
  · exact n11237_0_0j9
  · exact n11237_0_0j10
private theorem n11238_0_0j0 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11238_0_0v (by simp) n11238_0_0t0
private theorem n11238_0_0j1 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11238_0_0v (by simp) n11238_0_0t1
private theorem n11238_0_0j2 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11238_0_0v (by simp) n11238_0_0t2
private theorem n11238_0_0j3 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11238_0_0v (by simp) n11238_0_0t3
private theorem n11238_0_0j5 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11238_0_0v (by simp) n11238_0_0t5
private theorem n11238_0_0j6 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11238_0_0v (fun _ => activeSpan139) n11238_0_0t6
private theorem n11238_0_0j7 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11238_0_0v (by simp) n11238_0_0t7
private theorem n11238_0_0j8 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11238_0_0v (by simp) n11238_0_0t8
private theorem n11238_0_0j9 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11238_0_0v (by simp) n11238_0_0t9
private theorem n11238_0_0j4 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11238_valid endpointValue11239_valid endpointPass11238_4
private theorem n11238_0_0j10 : SpanFeatureComponent (atomOwner ⟨11238,by decide⟩) 139 (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) (⟨98451367,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11238_valid endpointValue11239_valid endpointPass11238_10
theorem atomReplay11238 : Numerics.SpanFeatureBounds (atomOwner ⟨11238,by decide⟩) (atomSpan ⟨11238,by decide⟩) (atomLeft ⟨11238,by decide⟩) (atomRight ⟨11238,by decide⟩) := by
  have hs : atomSpan ⟨11238,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11238,by decide⟩ = (⟨787597243,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11238,by decide⟩ = (⟨98451367,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11238_0_0j0
  · exact n11238_0_0j1
  · exact n11238_0_0j2
  · exact n11238_0_0j3
  · exact n11238_0_0j4
  · exact n11238_0_0j5
  · exact n11238_0_0j6
  · exact n11238_0_0j7
  · exact n11238_0_0j8
  · exact n11238_0_0j9
  · exact n11238_0_0j10
private theorem n11239_0_0j0 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11239_0_0v (by simp) n11239_0_0t0
private theorem n11239_0_0j1 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11239_0_0v (by simp) n11239_0_0t1
private theorem n11239_0_0j2 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11239_0_0v (by simp) n11239_0_0t2
private theorem n11239_0_0j3 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11239_0_0v (by simp) n11239_0_0t3
private theorem n11239_0_0j5 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11239_0_0v (by simp) n11239_0_0t5
private theorem n11239_0_0j6 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11239_0_0v (fun _ => activeSpan139) n11239_0_0t6
private theorem n11239_0_0j7 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11239_0_0v (by simp) n11239_0_0t7
private theorem n11239_0_0j8 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11239_0_0v (by simp) n11239_0_0t8
private theorem n11239_0_0j9 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11239_0_0v (by simp) n11239_0_0t9
private theorem n11239_0_0j4 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11239_valid endpointValue11240_valid endpointPass11239_4
private theorem n11239_0_0j10 : SpanFeatureComponent (atomOwner ⟨11239,by decide⟩) 139 (⟨98451367,141557760,by decide,by decide⟩ : ℚ) (⟨145856439,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11239_valid endpointValue11240_valid endpointPass11239_10
theorem atomReplay11239 : Numerics.SpanFeatureBounds (atomOwner ⟨11239,by decide⟩) (atomSpan ⟨11239,by decide⟩) (atomLeft ⟨11239,by decide⟩) (atomRight ⟨11239,by decide⟩) := by
  have hs : atomSpan ⟨11239,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11239,by decide⟩ = (⟨98451367,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11239,by decide⟩ = (⟨145856439,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11239_0_0j0
  · exact n11239_0_0j1
  · exact n11239_0_0j2
  · exact n11239_0_0j3
  · exact n11239_0_0j4
  · exact n11239_0_0j5
  · exact n11239_0_0j6
  · exact n11239_0_0j7
  · exact n11239_0_0j8
  · exact n11239_0_0j9
  · exact n11239_0_0j10
private theorem n11240_0_0j0 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11240_0_0v (by simp) n11240_0_0t0
private theorem n11240_0_0j1 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11240_0_0v (by simp) n11240_0_0t1
private theorem n11240_0_0j2 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11240_0_0v (by simp) n11240_0_0t2
private theorem n11240_0_0j3 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11240_0_0v (by simp) n11240_0_0t3
private theorem n11240_0_0j5 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11240_0_0v (by simp) n11240_0_0t5
private theorem n11240_0_0j6 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11240_0_0v (fun _ => activeSpan139) n11240_0_0t6
private theorem n11240_0_0j7 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11240_0_0v (by simp) n11240_0_0t7
private theorem n11240_0_0j8 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11240_0_0v (by simp) n11240_0_0t8
private theorem n11240_0_0j9 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11240_0_0v (by simp) n11240_0_0t9
private theorem n11240_0_0j4 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11240_valid endpointValue11241_valid endpointPass11240_4
private theorem n11240_0_0j10 : SpanFeatureComponent (atomOwner ⟨11240,by decide⟩) 139 (⟨145856439,209715200,by decide,by decide⟩ : ℚ) (⟨61534277,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11240_valid endpointValue11241_valid endpointPass11240_10
theorem atomReplay11240 : Numerics.SpanFeatureBounds (atomOwner ⟨11240,by decide⟩) (atomSpan ⟨11240,by decide⟩) (atomLeft ⟨11240,by decide⟩) (atomRight ⟨11240,by decide⟩) := by
  have hs : atomSpan ⟨11240,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11240,by decide⟩ = (⟨145856439,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11240,by decide⟩ = (⟨61534277,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11240_0_0j0
  · exact n11240_0_0j1
  · exact n11240_0_0j2
  · exact n11240_0_0j3
  · exact n11240_0_0j4
  · exact n11240_0_0j5
  · exact n11240_0_0j6
  · exact n11240_0_0j7
  · exact n11240_0_0j8
  · exact n11240_0_0j9
  · exact n11240_0_0j10
private theorem n11241_0_0j0 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11241_0_0v (by simp) n11241_0_0t0
private theorem n11241_0_0j1 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11241_0_0v (by simp) n11241_0_0t1
private theorem n11241_0_0j2 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11241_0_0v (by simp) n11241_0_0t2
private theorem n11241_0_0j3 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11241_0_0v (by simp) n11241_0_0t3
private theorem n11241_0_0j5 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11241_0_0v (by simp) n11241_0_0t5
private theorem n11241_0_0j6 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11241_0_0v (fun _ => activeSpan139) n11241_0_0t6
private theorem n11241_0_0j7 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11241_0_0v (by simp) n11241_0_0t7
private theorem n11241_0_0j8 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11241_0_0v (by simp) n11241_0_0t8
private theorem n11241_0_0j9 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11241_0_0v (by simp) n11241_0_0t9
private theorem n11241_0_0j4 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11241_valid endpointValue11242_valid endpointPass11241_4
private theorem n11241_0_0j10 : SpanFeatureComponent (atomOwner ⟨11241,by decide⟩) 139 (⟨61534277,88473600,by decide,by decide⟩ : ℚ) (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11241_valid endpointValue11242_valid endpointPass11241_10
theorem atomReplay11241 : Numerics.SpanFeatureBounds (atomOwner ⟨11241,by decide⟩) (atomSpan ⟨11241,by decide⟩) (atomLeft ⟨11241,by decide⟩) (atomRight ⟨11241,by decide⟩) := by
  have hs : atomSpan ⟨11241,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11241,by decide⟩ = (⟨61534277,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11241,by decide⟩ = (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11241_0_0j0
  · exact n11241_0_0j1
  · exact n11241_0_0j2
  · exact n11241_0_0j3
  · exact n11241_0_0j4
  · exact n11241_0_0j5
  · exact n11241_0_0j6
  · exact n11241_0_0j7
  · exact n11241_0_0j8
  · exact n11241_0_0j9
  · exact n11241_0_0j10
private theorem n11242_0_0j0 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11242_0_0v (by simp) n11242_0_0t0
private theorem n11242_0_0j1 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11242_0_0v (by simp) n11242_0_0t1
private theorem n11242_0_0j2 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11242_0_0v (by simp) n11242_0_0t2
private theorem n11242_0_0j3 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11242_0_0v (by simp) n11242_0_0t3
private theorem n11242_0_0j5 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11242_0_0v (by simp) n11242_0_0t5
private theorem n11242_0_0j6 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11242_0_0v (fun _ => activeSpan139) n11242_0_0t6
private theorem n11242_0_0j7 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11242_0_0v (by simp) n11242_0_0t7
private theorem n11242_0_0j8 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11242_0_0v (by simp) n11242_0_0t8
private theorem n11242_0_0j9 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11242_0_0v (by simp) n11242_0_0t9
private theorem n11242_0_0j4 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11242_valid endpointValue11243_valid endpointPass11242_4
private theorem n11242_0_0j10 : SpanFeatureComponent (atomOwner ⟨11242,by decide⟩) 139 (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) (⟨3646607,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11242_valid endpointValue11243_valid endpointPass11242_10
theorem atomReplay11242 : Numerics.SpanFeatureBounds (atomOwner ⟨11242,by decide⟩) (atomSpan ⟨11242,by decide⟩) (atomLeft ⟨11242,by decide⟩) (atomRight ⟨11242,by decide⟩) := by
  have hs : atomSpan ⟨11242,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11242,by decide⟩ = (⟨3938264299,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11242,by decide⟩ = (⟨3646607,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11242_0_0j0
  · exact n11242_0_0j1
  · exact n11242_0_0j2
  · exact n11242_0_0j3
  · exact n11242_0_0j4
  · exact n11242_0_0j5
  · exact n11242_0_0j6
  · exact n11242_0_0j7
  · exact n11242_0_0j8
  · exact n11242_0_0j9
  · exact n11242_0_0j10
private theorem n11243_0_0j0 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11243_0_0v (by simp) n11243_0_0t0
private theorem n11243_0_0j1 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11243_0_0v (by simp) n11243_0_0t1
private theorem n11243_0_0j2 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11243_0_0v (by simp) n11243_0_0t2
private theorem n11243_0_0j3 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11243_0_0v (by simp) n11243_0_0t3
private theorem n11243_0_0j5 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11243_0_0v (by simp) n11243_0_0t5
private theorem n11243_0_0j6 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11243_0_0v (fun _ => activeSpan139) n11243_0_0t6
private theorem n11243_0_0j7 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11243_0_0v (by simp) n11243_0_0t7
private theorem n11243_0_0j8 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11243_0_0v (by simp) n11243_0_0t8
private theorem n11243_0_0j9 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11243_0_0v (by simp) n11243_0_0t9
private theorem n11243_0_0j4 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11243_valid endpointValue11244_valid endpointPass11243_4
private theorem n11243_0_0j10 : SpanFeatureComponent (atomOwner ⟨11243,by decide⟩) 139 (⟨3646607,5242880,by decide,by decide⟩ : ℚ) (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11243_valid endpointValue11244_valid endpointPass11243_10
theorem atomReplay11243 : Numerics.SpanFeatureBounds (atomOwner ⟨11243,by decide⟩) (atomSpan ⟨11243,by decide⟩) (atomLeft ⟨11243,by decide⟩) (atomRight ⟨11243,by decide⟩) := by
  have hs : atomSpan ⟨11243,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11243,by decide⟩ = (⟨3646607,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11243,by decide⟩ = (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11243_0_0j0
  · exact n11243_0_0j1
  · exact n11243_0_0j2
  · exact n11243_0_0j3
  · exact n11243_0_0j4
  · exact n11243_0_0j5
  · exact n11243_0_0j6
  · exact n11243_0_0j7
  · exact n11243_0_0j8
  · exact n11243_0_0j9
  · exact n11243_0_0j10
private theorem n11244_0_0j0 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11244_0_0v (by simp) n11244_0_0t0
private theorem n11244_0_0j1 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11244_0_0v (by simp) n11244_0_0t1
private theorem n11244_0_0j2 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11244_0_0v (by simp) n11244_0_0t2
private theorem n11244_0_0j3 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11244_0_0v (by simp) n11244_0_0t3
private theorem n11244_0_0j5 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11244_0_0v (by simp) n11244_0_0t5
private theorem n11244_0_0j6 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11244_0_0v (fun _ => activeSpan139) n11244_0_0t6
private theorem n11244_0_0j7 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11244_0_0v (by simp) n11244_0_0t7
private theorem n11244_0_0j8 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11244_0_0v (by simp) n11244_0_0t8
private theorem n11244_0_0j9 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11244_0_0v (by simp) n11244_0_0t9
private theorem n11244_0_0j4 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11244_valid endpointValue11245_valid endpointPass11244_4
private theorem n11244_0_0j10 : SpanFeatureComponent (atomOwner ⟨11244,by decide⟩) 139 (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) (⟨961543,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11244_valid endpointValue11245_valid endpointPass11244_10
theorem atomReplay11244 : Numerics.SpanFeatureBounds (atomOwner ⟨11244,by decide⟩) (atomSpan ⟨11244,by decide⟩) (atomLeft ⟨11244,by decide⟩) (atomRight ⟨11244,by decide⟩) := by
  have hs : atomSpan ⟨11244,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11244,by decide⟩ = (⟨787681501,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11244,by decide⟩ = (⟨961543,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11244_0_0j0
  · exact n11244_0_0j1
  · exact n11244_0_0j2
  · exact n11244_0_0j3
  · exact n11244_0_0j4
  · exact n11244_0_0j5
  · exact n11244_0_0j6
  · exact n11244_0_0j7
  · exact n11244_0_0j8
  · exact n11244_0_0j9
  · exact n11244_0_0j10
private theorem n11245_0_0j0 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11245_0_0v (by simp) n11245_0_0t0
private theorem n11245_0_0j1 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11245_0_0v (by simp) n11245_0_0t1
private theorem n11245_0_0j2 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11245_0_0v (by simp) n11245_0_0t2
private theorem n11245_0_0j3 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11245_0_0v (by simp) n11245_0_0t3
private theorem n11245_0_0j5 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11245_0_0v (by simp) n11245_0_0t5
private theorem n11245_0_0j6 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11245_0_0v (fun _ => activeSpan139) n11245_0_0t6
private theorem n11245_0_0j7 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11245_0_0v (by simp) n11245_0_0t7
private theorem n11245_0_0j8 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11245_0_0v (by simp) n11245_0_0t8
private theorem n11245_0_0j9 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11245_0_0v (by simp) n11245_0_0t9
private theorem n11245_0_0j4 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11245_valid endpointValue11246_valid endpointPass11245_4
private theorem n11245_0_0j10 : SpanFeatureComponent (atomOwner ⟨11245,by decide⟩) 139 (⟨961543,1382400,by decide,by decide⟩ : ℚ) (⟨145872349,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11245_valid endpointValue11246_valid endpointPass11245_10
theorem atomReplay11245 : Numerics.SpanFeatureBounds (atomOwner ⟨11245,by decide⟩) (atomSpan ⟨11245,by decide⟩) (atomLeft ⟨11245,by decide⟩) (atomRight ⟨11245,by decide⟩) := by
  have hs : atomSpan ⟨11245,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11245,by decide⟩ = (⟨961543,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11245,by decide⟩ = (⟨145872349,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11245_0_0j0
  · exact n11245_0_0j1
  · exact n11245_0_0j2
  · exact n11245_0_0j3
  · exact n11245_0_0j4
  · exact n11245_0_0j5
  · exact n11245_0_0j6
  · exact n11245_0_0j7
  · exact n11245_0_0j8
  · exact n11245_0_0j9
  · exact n11245_0_0j10
private theorem n11246_0_0j0 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11246_0_0v (by simp) n11246_0_0t0
private theorem n11246_0_0j1 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11246_0_0v (by simp) n11246_0_0t1
private theorem n11246_0_0j2 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11246_0_0v (by simp) n11246_0_0t2
private theorem n11246_0_0j3 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11246_0_0v (by simp) n11246_0_0t3
private theorem n11246_0_0j5 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11246_0_0v (by simp) n11246_0_0t5
private theorem n11246_0_0j6 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11246_0_0v (fun _ => activeSpan139) n11246_0_0t6
private theorem n11246_0_0j7 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11246_0_0v (by simp) n11246_0_0t7
private theorem n11246_0_0j8 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11246_0_0v (by simp) n11246_0_0t8
private theorem n11246_0_0j9 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11246_0_0v (by simp) n11246_0_0t9
private theorem n11246_0_0j4 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11246_valid endpointValue11247_valid endpointPass11246_4
private theorem n11246_0_0j10 : SpanFeatureComponent (atomOwner ⟨11246,by decide⟩) 139 (⟨145872349,209715200,by decide,by decide⟩ : ℚ) (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11246_valid endpointValue11247_valid endpointPass11246_10
theorem atomReplay11246 : Numerics.SpanFeatureBounds (atomOwner ⟨11246,by decide⟩) (atomSpan ⟨11246,by decide⟩) (atomLeft ⟨11246,by decide⟩) (atomRight ⟨11246,by decide⟩) := by
  have hs : atomSpan ⟨11246,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11246,by decide⟩ = (⟨145872349,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11246,by decide⟩ = (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11246_0_0j0
  · exact n11246_0_0j1
  · exact n11246_0_0j2
  · exact n11246_0_0j3
  · exact n11246_0_0j4
  · exact n11246_0_0j5
  · exact n11246_0_0j6
  · exact n11246_0_0j7
  · exact n11246_0_0j8
  · exact n11246_0_0j9
  · exact n11246_0_0j10
private theorem n11247_0_0j0 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11247_0_0v (by simp) n11247_0_0t0
private theorem n11247_0_0j1 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11247_0_0v (by simp) n11247_0_0t1
private theorem n11247_0_0j2 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11247_0_0v (by simp) n11247_0_0t2
private theorem n11247_0_0j3 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11247_0_0v (by simp) n11247_0_0t3
private theorem n11247_0_0j5 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11247_0_0v (by simp) n11247_0_0t5
private theorem n11247_0_0j6 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11247_0_0v (fun _ => activeSpan139) n11247_0_0t6
private theorem n11247_0_0j7 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11247_0_0v (by simp) n11247_0_0t7
private theorem n11247_0_0j8 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11247_0_0v (by simp) n11247_0_0t8
private theorem n11247_0_0j9 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11247_0_0v (by simp) n11247_0_0t9
private theorem n11247_0_0j4 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11247_valid endpointValue11248_valid endpointPass11247_4
private theorem n11247_0_0j10 : SpanFeatureComponent (atomOwner ⟨11247,by decide⟩) 139 (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) (⟨492328423,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11247_valid endpointValue11248_valid endpointPass11247_10
theorem atomReplay11247 : Numerics.SpanFeatureBounds (atomOwner ⟨11247,by decide⟩) (atomSpan ⟨11247,by decide⟩) (atomLeft ⟨11247,by decide⟩) (atomRight ⟨11247,by decide⟩) := by
  have hs : atomSpan ⟨11247,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11247,by decide⟩ = (⟨6301744513,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11247,by decide⟩ = (⟨492328423,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11247_0_0j0
  · exact n11247_0_0j1
  · exact n11247_0_0j2
  · exact n11247_0_0j3
  · exact n11247_0_0j4
  · exact n11247_0_0j5
  · exact n11247_0_0j6
  · exact n11247_0_0j7
  · exact n11247_0_0j8
  · exact n11247_0_0j9
  · exact n11247_0_0j10
private theorem n11248_0_0j0 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11248_0_0v (by simp) n11248_0_0t0
private theorem n11248_0_0j1 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11248_0_0v (by simp) n11248_0_0t1
private theorem n11248_0_0j2 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11248_0_0v (by simp) n11248_0_0t2
private theorem n11248_0_0j3 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11248_0_0v (by simp) n11248_0_0t3
private theorem n11248_0_0j5 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11248_0_0v (by simp) n11248_0_0t5
private theorem n11248_0_0j6 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11248_0_0v (fun _ => activeSpan139) n11248_0_0t6
private theorem n11248_0_0j7 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11248_0_0v (by simp) n11248_0_0t7
private theorem n11248_0_0j8 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11248_0_0v (by simp) n11248_0_0t8
private theorem n11248_0_0j9 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11248_0_0v (by simp) n11248_0_0t9
private theorem n11248_0_0j4 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11248_valid endpointValue11249_valid endpointPass11248_4
private theorem n11248_0_0j10 : SpanFeatureComponent (atomOwner ⟨11248,by decide⟩) 139 (⟨492328423,707788800,by decide,by decide⟩ : ℚ) (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11248_valid endpointValue11249_valid endpointPass11248_10
theorem atomReplay11248 : Numerics.SpanFeatureBounds (atomOwner ⟨11248,by decide⟩) (atomSpan ⟨11248,by decide⟩) (atomLeft ⟨11248,by decide⟩) (atomRight ⟨11248,by decide⟩) := by
  have hs : atomSpan ⟨11248,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11248,by decide⟩ = (⟨492328423,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11248,by decide⟩ = (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11248_0_0j0
  · exact n11248_0_0j1
  · exact n11248_0_0j2
  · exact n11248_0_0j3
  · exact n11248_0_0j4
  · exact n11248_0_0j5
  · exact n11248_0_0j6
  · exact n11248_0_0j7
  · exact n11248_0_0j8
  · exact n11248_0_0j9
  · exact n11248_0_0j10
private theorem n11249_0_0j0 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11249_0_0v (by simp) n11249_0_0t0
private theorem n11249_0_0j1 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11249_0_0v (by simp) n11249_0_0t1
private theorem n11249_0_0j2 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11249_0_0v (by simp) n11249_0_0t2
private theorem n11249_0_0j3 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11249_0_0v (by simp) n11249_0_0t3
private theorem n11249_0_0j5 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11249_0_0v (by simp) n11249_0_0t5
private theorem n11249_0_0j6 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11249_0_0v (fun _ => activeSpan139) n11249_0_0t6
private theorem n11249_0_0j7 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11249_0_0v (by simp) n11249_0_0t7
private theorem n11249_0_0j8 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11249_0_0v (by simp) n11249_0_0t8
private theorem n11249_0_0j9 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11249_0_0v (by simp) n11249_0_0t9
private theorem n11249_0_0j4 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11249_valid endpointValue11250_valid endpointPass11249_4
private theorem n11249_0_0j10 : SpanFeatureComponent (atomOwner ⟨11249,by decide⟩) 139 (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) (⟨455877,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11249_valid endpointValue11250_valid endpointPass11249_10
theorem atomReplay11249 : Numerics.SpanFeatureBounds (atomOwner ⟨11249,by decide⟩) (atomSpan ⟨11249,by decide⟩) (atomLeft ⟨11249,by decide⟩) (atomRight ⟨11249,by decide⟩) := by
  have hs : atomSpan ⟨11249,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11249,by decide⟩ = (⟨787740401,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11249,by decide⟩ = (⟨455877,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11249_0_0j0
  · exact n11249_0_0j1
  · exact n11249_0_0j2
  · exact n11249_0_0j3
  · exact n11249_0_0j4
  · exact n11249_0_0j5
  · exact n11249_0_0j6
  · exact n11249_0_0j7
  · exact n11249_0_0j8
  · exact n11249_0_0j9
  · exact n11249_0_0j10
private theorem n11250_0_0j0 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11250_0_0v (by simp) n11250_0_0t0
private theorem n11250_0_0j1 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11250_0_0v (by simp) n11250_0_0t1
private theorem n11250_0_0j2 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11250_0_0v (by simp) n11250_0_0t2
private theorem n11250_0_0j3 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11250_0_0v (by simp) n11250_0_0t3
private theorem n11250_0_0j5 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11250_0_0v (by simp) n11250_0_0t5
private theorem n11250_0_0j6 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11250_0_0v (fun _ => activeSpan139) n11250_0_0t6
private theorem n11250_0_0j7 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11250_0_0v (by simp) n11250_0_0t7
private theorem n11250_0_0j8 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11250_0_0v (by simp) n11250_0_0t8
private theorem n11250_0_0j9 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11250_0_0v (by simp) n11250_0_0t9
private theorem n11250_0_0j4 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11250_valid endpointValue11251_valid endpointPass11250_4
private theorem n11250_0_0j10 : SpanFeatureComponent (atomOwner ⟨11250,by decide⟩) 139 (⟨455877,655360,by decide,by decide⟩ : ℚ) (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11250_valid endpointValue11251_valid endpointPass11250_10
theorem atomReplay11250 : Numerics.SpanFeatureBounds (atomOwner ⟨11250,by decide⟩) (atomSpan ⟨11250,by decide⟩) (atomLeft ⟨11250,by decide⟩) (atomRight ⟨11250,by decide⟩) := by
  have hs : atomSpan ⟨11250,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11250,by decide⟩ = (⟨455877,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11250,by decide⟩ = (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11250_0_0j0
  · exact n11250_0_0j1
  · exact n11250_0_0j2
  · exact n11250_0_0j3
  · exact n11250_0_0j4
  · exact n11250_0_0j5
  · exact n11250_0_0j6
  · exact n11250_0_0j7
  · exact n11250_0_0j8
  · exact n11250_0_0j9
  · exact n11250_0_0j10
private theorem n11251_0_0j0 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11251_0_0v (by simp) n11251_0_0t0
private theorem n11251_0_0j1 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11251_0_0v (by simp) n11251_0_0t1
private theorem n11251_0_0j2 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11251_0_0v (by simp) n11251_0_0t2
private theorem n11251_0_0j3 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11251_0_0v (by simp) n11251_0_0t3
private theorem n11251_0_0j5 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11251_0_0v (by simp) n11251_0_0t5
private theorem n11251_0_0j6 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11251_0_0v (fun _ => activeSpan139) n11251_0_0t6
private theorem n11251_0_0j7 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11251_0_0v (by simp) n11251_0_0t7
private theorem n11251_0_0j8 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11251_0_0v (by simp) n11251_0_0t8
private theorem n11251_0_0j9 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11251_0_0v (by simp) n11251_0_0t9
private theorem n11251_0_0j4 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11251_valid endpointValue11252_valid endpointPass11251_4
private theorem n11251_0_0j10 : SpanFeatureComponent (atomOwner ⟨11251,by decide⟩) 139 (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) (⟨492366221,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11251_valid endpointValue11252_valid endpointPass11251_10
theorem atomReplay11251 : Numerics.SpanFeatureBounds (atomOwner ⟨11251,by decide⟩) (atomSpan ⟨11251,by decide⟩) (atomLeft ⟨11251,by decide⟩) (atomRight ⟨11251,by decide⟩) := by
  have hs : atomSpan ⟨11251,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11251,by decide⟩ = (⟨3938853203,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11251,by decide⟩ = (⟨492366221,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11251_0_0j0
  · exact n11251_0_0j1
  · exact n11251_0_0j2
  · exact n11251_0_0j3
  · exact n11251_0_0j4
  · exact n11251_0_0j5
  · exact n11251_0_0j6
  · exact n11251_0_0j7
  · exact n11251_0_0j8
  · exact n11251_0_0j9
  · exact n11251_0_0j10
private theorem n11252_0_0j0 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11252_0_0v (by simp) n11252_0_0t0
private theorem n11252_0_0j1 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11252_0_0v (by simp) n11252_0_0t1
private theorem n11252_0_0j2 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11252_0_0v (by simp) n11252_0_0t2
private theorem n11252_0_0j3 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11252_0_0v (by simp) n11252_0_0t3
private theorem n11252_0_0j5 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11252_0_0v (by simp) n11252_0_0t5
private theorem n11252_0_0j6 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11252_0_0v (fun _ => activeSpan139) n11252_0_0t6
private theorem n11252_0_0j7 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11252_0_0v (by simp) n11252_0_0t7
private theorem n11252_0_0j8 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11252_0_0v (by simp) n11252_0_0t8
private theorem n11252_0_0j9 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11252_0_0v (by simp) n11252_0_0t9
private theorem n11252_0_0j4 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11252_valid endpointValue11253_valid endpointPass11252_4
private theorem n11252_0_0j10 : SpanFeatureComponent (atomOwner ⟨11252,by decide⟩) 139 (⟨492366221,707788800,by decide,by decide⟩ : ℚ) (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11252_valid endpointValue11253_valid endpointPass11252_10
theorem atomReplay11252 : Numerics.SpanFeatureBounds (atomOwner ⟨11252,by decide⟩) (atomSpan ⟨11252,by decide⟩) (atomLeft ⟨11252,by decide⟩) (atomRight ⟨11252,by decide⟩) := by
  have hs : atomSpan ⟨11252,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11252,by decide⟩ = (⟨492366221,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11252,by decide⟩ = (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11252_0_0j0
  · exact n11252_0_0j1
  · exact n11252_0_0j2
  · exact n11252_0_0j3
  · exact n11252_0_0j4
  · exact n11252_0_0j5
  · exact n11252_0_0j6
  · exact n11252_0_0j7
  · exact n11252_0_0j8
  · exact n11252_0_0j9
  · exact n11252_0_0j10
private theorem n11253_0_0j0 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11253_0_0v (by simp) n11253_0_0t0
private theorem n11253_0_0j1 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11253_0_0v (by simp) n11253_0_0t1
private theorem n11253_0_0j2 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11253_0_0v (by simp) n11253_0_0t2
private theorem n11253_0_0j3 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11253_0_0v (by simp) n11253_0_0t3
private theorem n11253_0_0j5 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11253_0_0v (by simp) n11253_0_0t5
private theorem n11253_0_0j6 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11253_0_0v (fun _ => activeSpan139) n11253_0_0t6
private theorem n11253_0_0j7 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11253_0_0v (by simp) n11253_0_0t7
private theorem n11253_0_0j8 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11253_0_0v (by simp) n11253_0_0t8
private theorem n11253_0_0j9 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11253_0_0v (by simp) n11253_0_0t9
private theorem n11253_0_0j4 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11253_valid endpointValue11254_valid endpointPass11253_4
private theorem n11253_0_0j10 : SpanFeatureComponent (atomOwner ⟨11253,by decide⟩) 139 (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) (⟨145889147,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11253_valid endpointValue11254_valid endpointPass11253_10
theorem atomReplay11253 : Numerics.SpanFeatureBounds (atomOwner ⟨11253,by decide⟩) (atomSpan ⟨11253,by decide⟩) (atomLeft ⟨11253,by decide⟩) (atomRight ⟨11253,by decide⟩) := by
  have hs : atomSpan ⟨11253,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11253,by decide⟩ = (⟨6302349263,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11253,by decide⟩ = (⟨145889147,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11253_0_0j0
  · exact n11253_0_0j1
  · exact n11253_0_0j2
  · exact n11253_0_0j3
  · exact n11253_0_0j4
  · exact n11253_0_0j5
  · exact n11253_0_0j6
  · exact n11253_0_0j7
  · exact n11253_0_0j8
  · exact n11253_0_0j9
  · exact n11253_0_0j10
private theorem n11254_0_0j0 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11254_0_0v (by simp) n11254_0_0t0
private theorem n11254_0_0j1 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11254_0_0v (by simp) n11254_0_0t1
private theorem n11254_0_0j2 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11254_0_0v (by simp) n11254_0_0t2
private theorem n11254_0_0j3 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11254_0_0v (by simp) n11254_0_0t3
private theorem n11254_0_0j5 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11254_0_0v (by simp) n11254_0_0t5
private theorem n11254_0_0j6 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11254_0_0v (fun _ => activeSpan139) n11254_0_0t6
private theorem n11254_0_0j7 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11254_0_0v (by simp) n11254_0_0t7
private theorem n11254_0_0j8 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11254_0_0v (by simp) n11254_0_0t8
private theorem n11254_0_0j9 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11254_0_0v (by simp) n11254_0_0t9
private theorem n11254_0_0j4 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11254_valid endpointValue11255_valid endpointPass11254_4
private theorem n11254_0_0j10 : SpanFeatureComponent (atomOwner ⟨11254,by decide⟩) 139 (⟨145889147,209715200,by decide,by decide⟩ : ℚ) (⟨307741,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11254_valid endpointValue11255_valid endpointPass11254_10
theorem atomReplay11254 : Numerics.SpanFeatureBounds (atomOwner ⟨11254,by decide⟩) (atomSpan ⟨11254,by decide⟩) (atomLeft ⟨11254,by decide⟩) (atomRight ⟨11254,by decide⟩) := by
  have hs : atomSpan ⟨11254,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11254,by decide⟩ = (⟨145889147,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11254,by decide⟩ = (⟨307741,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11254_0_0j0
  · exact n11254_0_0j1
  · exact n11254_0_0j2
  · exact n11254_0_0j3
  · exact n11254_0_0j4
  · exact n11254_0_0j5
  · exact n11254_0_0j6
  · exact n11254_0_0j7
  · exact n11254_0_0j8
  · exact n11254_0_0j9
  · exact n11254_0_0j10
private theorem n11255_0_0j0 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11255_0_0v (by simp) n11255_0_0t0
private theorem n11255_0_0j1 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11255_0_0v (by simp) n11255_0_0t1
private theorem n11255_0_0j2 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11255_0_0v (by simp) n11255_0_0t2
private theorem n11255_0_0j3 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11255_0_0v (by simp) n11255_0_0t3
private theorem n11255_0_0j5 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11255_0_0v (by simp) n11255_0_0t5
private theorem n11255_0_0j6 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11255_0_0v (fun _ => activeSpan139) n11255_0_0t6
private theorem n11255_0_0j7 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11255_0_0v (by simp) n11255_0_0t7
private theorem n11255_0_0j8 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11255_0_0v (by simp) n11255_0_0t8
private theorem n11255_0_0j9 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11255_0_0v (by simp) n11255_0_0t9
private theorem n11255_0_0j4 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11255_valid endpointValue11256_valid endpointPass11255_4
private theorem n11255_0_0j10 : SpanFeatureComponent (atomOwner ⟨11255,by decide⟩) 139 (⟨307741,442368,by decide,by decide⟩ : ℚ) (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11255_valid endpointValue11256_valid endpointPass11255_10
theorem atomReplay11255 : Numerics.SpanFeatureBounds (atomOwner ⟨11255,by decide⟩) (atomSpan ⟨11255,by decide⟩) (atomLeft ⟨11255,by decide⟩) (atomRight ⟨11255,by decide⟩) := by
  have hs : atomSpan ⟨11255,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11255,by decide⟩ = (⟨307741,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11255,by decide⟩ = (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11255_0_0j0
  · exact n11255_0_0j1
  · exact n11255_0_0j2
  · exact n11255_0_0j3
  · exact n11255_0_0j4
  · exact n11255_0_0j5
  · exact n11255_0_0j6
  · exact n11255_0_0j7
  · exact n11255_0_0j8
  · exact n11255_0_0j9
  · exact n11255_0_0j10
private theorem n11256_0_0j0 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11256_0_0v (by simp) n11256_0_0t0
private theorem n11256_0_0j1 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11256_0_0v (by simp) n11256_0_0t1
private theorem n11256_0_0j2 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11256_0_0v (by simp) n11256_0_0t2
private theorem n11256_0_0j3 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11256_0_0v (by simp) n11256_0_0t3
private theorem n11256_0_0j5 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11256_0_0v (by simp) n11256_0_0t5
private theorem n11256_0_0j6 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11256_0_0v (fun _ => activeSpan139) n11256_0_0t6
private theorem n11256_0_0j7 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11256_0_0v (by simp) n11256_0_0t7
private theorem n11256_0_0j8 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11256_0_0v (by simp) n11256_0_0t8
private theorem n11256_0_0j9 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11256_0_0v (by simp) n11256_0_0t9
private theorem n11256_0_0j4 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11256_valid endpointValue11257_valid endpointPass11256_4
private theorem n11256_0_0j10 : SpanFeatureComponent (atomOwner ⟨11256,by decide⟩) 139 (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11256_valid endpointValue11257_valid endpointPass11256_10
theorem atomReplay11256 : Numerics.SpanFeatureBounds (atomOwner ⟨11256,by decide⟩) (atomSpan ⟨11256,by decide⟩) (atomLeft ⟨11256,by decide⟩) (atomRight ⟨11256,by decide⟩) := by
  have hs : atomSpan ⟨11256,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11256,by decide⟩ = (⟨1167147837,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11256,by decide⟩ = (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11256_0_0j0
  · exact n11256_0_0j1
  · exact n11256_0_0j2
  · exact n11256_0_0j3
  · exact n11256_0_0j4
  · exact n11256_0_0j5
  · exact n11256_0_0j6
  · exact n11256_0_0j7
  · exact n11256_0_0j8
  · exact n11256_0_0j9
  · exact n11256_0_0j10
private theorem n11257_0_0j0 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11257_0_0v (by simp) n11257_0_0t0
private theorem n11257_0_0j1 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11257_0_0v (by simp) n11257_0_0t1
private theorem n11257_0_0j2 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11257_0_0v (by simp) n11257_0_0t2
private theorem n11257_0_0j3 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11257_0_0v (by simp) n11257_0_0t3
private theorem n11257_0_0j5 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11257_0_0v (by simp) n11257_0_0t5
private theorem n11257_0_0j6 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11257_0_0v (fun _ => activeSpan139) n11257_0_0t6
private theorem n11257_0_0j7 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11257_0_0v (by simp) n11257_0_0t7
private theorem n11257_0_0j8 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11257_0_0v (by simp) n11257_0_0t8
private theorem n11257_0_0j9 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11257_0_0v (by simp) n11257_0_0t9
private theorem n11257_0_0j4 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11257_valid endpointValue11258_valid endpointPass11257_4
private theorem n11257_0_0j10 : SpanFeatureComponent (atomOwner ⟨11257,by decide⟩) 139 (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11257_valid endpointValue11258_valid endpointPass11257_10
theorem atomReplay11257 : Numerics.SpanFeatureBounds (atomOwner ⟨11257,by decide⟩) (atomSpan ⟨11257,by decide⟩) (atomLeft ⟨11257,by decide⟩) (atomRight ⟨11257,by decide⟩) := by
  have hs : atomSpan ⟨11257,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11257,by decide⟩ = (⟨787832651,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11257,by decide⟩ = (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11257_0_0j0
  · exact n11257_0_0j1
  · exact n11257_0_0j2
  · exact n11257_0_0j3
  · exact n11257_0_0j4
  · exact n11257_0_0j5
  · exact n11257_0_0j6
  · exact n11257_0_0j7
  · exact n11257_0_0j8
  · exact n11257_0_0j9
  · exact n11257_0_0j10
private theorem n11258_0_0j0 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11258_0_0v (by simp) n11258_0_0t0
private theorem n11258_0_0j1 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11258_0_0v (by simp) n11258_0_0t1
private theorem n11258_0_0j2 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11258_0_0v (by simp) n11258_0_0t2
private theorem n11258_0_0j3 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11258_0_0v (by simp) n11258_0_0t3
private theorem n11258_0_0j5 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11258_0_0v (by simp) n11258_0_0t5
private theorem n11258_0_0j6 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11258_0_0v (fun _ => activeSpan139) n11258_0_0t6
private theorem n11258_0_0j7 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11258_0_0v (by simp) n11258_0_0t7
private theorem n11258_0_0j8 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11258_0_0v (by simp) n11258_0_0t8
private theorem n11258_0_0j9 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11258_0_0v (by simp) n11258_0_0t9
private theorem n11258_0_0j4 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11258_valid endpointValue11259_valid endpointPass11258_4
private theorem n11258_0_0j10 : SpanFeatureComponent (atomOwner ⟨11258,by decide⟩) 139 (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) (⟨18237233,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11258_valid endpointValue11259_valid endpointPass11258_10
theorem atomReplay11258 : Numerics.SpanFeatureBounds (atomOwner ⟨11258,by decide⟩) (atomSpan ⟨11258,by decide⟩) (atomLeft ⟨11258,by decide⟩) (atomRight ⟨11258,by decide⟩) := by
  have hs : atomSpan ⟨11258,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11258,by decide⟩ = (⟨31513621717,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11258,by decide⟩ = (⟨18237233,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11258_0_0j0
  · exact n11258_0_0j1
  · exact n11258_0_0j2
  · exact n11258_0_0j3
  · exact n11258_0_0j4
  · exact n11258_0_0j5
  · exact n11258_0_0j6
  · exact n11258_0_0j7
  · exact n11258_0_0j8
  · exact n11258_0_0j9
  · exact n11258_0_0j10
private theorem n11259_0_0j0 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11259_0_0v (by simp) n11259_0_0t0
private theorem n11259_0_0j1 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11259_0_0v (by simp) n11259_0_0t1
private theorem n11259_0_0j2 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11259_0_0v (by simp) n11259_0_0t2
private theorem n11259_0_0j3 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11259_0_0v (by simp) n11259_0_0t3
private theorem n11259_0_0j5 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11259_0_0v (by simp) n11259_0_0t5
private theorem n11259_0_0j6 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11259_0_0v (fun _ => activeSpan139) n11259_0_0t6
private theorem n11259_0_0j7 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11259_0_0v (by simp) n11259_0_0t7
private theorem n11259_0_0j8 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11259_0_0v (by simp) n11259_0_0t8
private theorem n11259_0_0j9 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11259_0_0v (by simp) n11259_0_0t9
private theorem n11259_0_0j4 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11259_valid endpointValue11260_valid endpointPass11259_4
private theorem n11259_0_0j10 : SpanFeatureComponent (atomOwner ⟨11259,by decide⟩) 139 (⟨18237233,26214400,by decide,by decide⟩ : ℚ) (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11259_valid endpointValue11260_valid endpointPass11259_10
theorem atomReplay11259 : Numerics.SpanFeatureBounds (atomOwner ⟨11259,by decide⟩) (atomSpan ⟨11259,by decide⟩) (atomLeft ⟨11259,by decide⟩) (atomRight ⟨11259,by decide⟩) := by
  have hs : atomSpan ⟨11259,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11259,by decide⟩ = (⟨18237233,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11259,by decide⟩ = (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11259_0_0j0
  · exact n11259_0_0j1
  · exact n11259_0_0j2
  · exact n11259_0_0j3
  · exact n11259_0_0j4
  · exact n11259_0_0j5
  · exact n11259_0_0j6
  · exact n11259_0_0j7
  · exact n11259_0_0j8
  · exact n11259_0_0j9
  · exact n11259_0_0j10
private theorem n11260_0_0j0 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11260_0_0v (by simp) n11260_0_0t0
private theorem n11260_0_0j1 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11260_0_0v (by simp) n11260_0_0t1
private theorem n11260_0_0j2 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11260_0_0v (by simp) n11260_0_0t2
private theorem n11260_0_0j3 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11260_0_0v (by simp) n11260_0_0t3
private theorem n11260_0_0j5 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11260_0_0v (by simp) n11260_0_0t5
private theorem n11260_0_0j6 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11260_0_0v (fun _ => activeSpan139) n11260_0_0t6
private theorem n11260_0_0j7 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11260_0_0v (by simp) n11260_0_0t7
private theorem n11260_0_0j8 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11260_0_0v (by simp) n11260_0_0t8
private theorem n11260_0_0j9 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11260_0_0v (by simp) n11260_0_0t9
private theorem n11260_0_0j4 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11260_valid endpointValue11261_valid endpointPass11260_4
private theorem n11260_0_0j10 : SpanFeatureComponent (atomOwner ⟨11260,by decide⟩) 139 (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11260_valid endpointValue11261_valid endpointPass11260_10
theorem atomReplay11260 : Numerics.SpanFeatureBounds (atomOwner ⟨11260,by decide⟩) (atomSpan ⟨11260,by decide⟩) (atomLeft ⟨11260,by decide⟩) (atomRight ⟨11260,by decide⟩) := by
  have hs : atomSpan ⟨11260,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11260,by decide⟩ = (⟨6302851351,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11260,by decide⟩ = (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11260_0_0j0
  · exact n11260_0_0j1
  · exact n11260_0_0j2
  · exact n11260_0_0j3
  · exact n11260_0_0j4
  · exact n11260_0_0j5
  · exact n11260_0_0j6
  · exact n11260_0_0j7
  · exact n11260_0_0j8
  · exact n11260_0_0j9
  · exact n11260_0_0j10
private theorem n11261_0_0j0 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11261_0_0v (by simp) n11261_0_0t0
private theorem n11261_0_0j1 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11261_0_0v (by simp) n11261_0_0t1
private theorem n11261_0_0j2 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11261_0_0v (by simp) n11261_0_0t2
private theorem n11261_0_0j3 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11261_0_0v (by simp) n11261_0_0t3
private theorem n11261_0_0j5 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11261_0_0v (by simp) n11261_0_0t5
private theorem n11261_0_0j6 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11261_0_0v (fun _ => activeSpan139) n11261_0_0t6
private theorem n11261_0_0j7 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11261_0_0v (by simp) n11261_0_0t7
private theorem n11261_0_0j8 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11261_0_0v (by simp) n11261_0_0t8
private theorem n11261_0_0j9 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11261_0_0v (by simp) n11261_0_0t9
private theorem n11261_0_0j4 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11261_valid endpointValue11262_valid endpointPass11261_4
private theorem n11261_0_0j10 : SpanFeatureComponent (atomOwner ⟨11261,by decide⟩) 139 (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) (⟨61553161,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11261_valid endpointValue11262_valid endpointPass11261_10
theorem atomReplay11261 : Numerics.SpanFeatureBounds (atomOwner ⟨11261,by decide⟩) (atomSpan ⟨11261,by decide⟩) (atomLeft ⟨11261,by decide⟩) (atomRight ⟨11261,by decide⟩) := by
  have hs : atomSpan ⟨11261,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11261,by decide⟩ = (⟨3939322013,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11261,by decide⟩ = (⟨61553161,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11261_0_0j0
  · exact n11261_0_0j1
  · exact n11261_0_0j2
  · exact n11261_0_0j3
  · exact n11261_0_0j4
  · exact n11261_0_0j5
  · exact n11261_0_0j6
  · exact n11261_0_0j7
  · exact n11261_0_0j8
  · exact n11261_0_0j9
  · exact n11261_0_0j10
private theorem n11262_0_0j0 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11262_0_0v (by simp) n11262_0_0t0
private theorem n11262_0_0j1 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11262_0_0v (by simp) n11262_0_0t1
private theorem n11262_0_0j2 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11262_0_0v (by simp) n11262_0_0t2
private theorem n11262_0_0j3 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11262_0_0v (by simp) n11262_0_0t3
private theorem n11262_0_0j5 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11262_0_0v (by simp) n11262_0_0t5
private theorem n11262_0_0j6 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11262_0_0v (fun _ => activeSpan139) n11262_0_0t6
private theorem n11262_0_0j7 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11262_0_0v (by simp) n11262_0_0t7
private theorem n11262_0_0j8 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11262_0_0v (by simp) n11262_0_0t8
private theorem n11262_0_0j9 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11262_0_0v (by simp) n11262_0_0t9
private theorem n11262_0_0j4 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11262_valid endpointValue11263_valid endpointPass11262_4
private theorem n11262_0_0j10 : SpanFeatureComponent (atomOwner ⟨11262,by decide⟩) 139 (⟨61553161,88473600,by decide,by decide⟩ : ℚ) (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11262_valid endpointValue11263_valid endpointPass11262_10
theorem atomReplay11262 : Numerics.SpanFeatureBounds (atomOwner ⟨11262,by decide⟩) (atomSpan ⟨11262,by decide⟩) (atomLeft ⟨11262,by decide⟩) (atomRight ⟨11262,by decide⟩) := by
  have hs : atomSpan ⟨11262,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11262,by decide⟩ = (⟨61553161,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11262,by decide⟩ = (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11262_0_0j0
  · exact n11262_0_0j1
  · exact n11262_0_0j2
  · exact n11262_0_0j3
  · exact n11262_0_0j4
  · exact n11262_0_0j5
  · exact n11262_0_0j6
  · exact n11262_0_0j7
  · exact n11262_0_0j8
  · exact n11262_0_0j9
  · exact n11262_0_0j10
private theorem n11263_0_0j0 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11263_0_0v (by simp) n11263_0_0t0
private theorem n11263_0_0j1 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11263_0_0v (by simp) n11263_0_0t1
private theorem n11263_0_0j2 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11263_0_0v (by simp) n11263_0_0t2
private theorem n11263_0_0j3 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11263_0_0v (by simp) n11263_0_0t3
private theorem n11263_0_0j5 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11263_0_0v (by simp) n11263_0_0t5
private theorem n11263_0_0j6 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11263_0_0v (fun _ => activeSpan139) n11263_0_0t6
private theorem n11263_0_0j7 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11263_0_0v (by simp) n11263_0_0t7
private theorem n11263_0_0j8 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11263_0_0v (by simp) n11263_0_0t8
private theorem n11263_0_0j9 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11263_0_0v (by simp) n11263_0_0t9
private theorem n11263_0_0j4 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11263_valid endpointValue11264_valid endpointPass11263_4
private theorem n11263_0_0j10 : SpanFeatureComponent (atomOwner ⟨11263,by decide⟩) 139 (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) (⟨29181357,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11263_valid endpointValue11264_valid endpointPass11263_10
theorem atomReplay11263 : Numerics.SpanFeatureBounds (atomOwner ⟨11263,by decide⟩) (atomSpan ⟨11263,by decide⟩) (atomLeft ⟨11263,by decide⟩) (atomRight ⟨11263,by decide⟩) := by
  have hs : atomSpan ⟨11263,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11263,by decide⟩ = (⟨31515541399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11263,by decide⟩ = (⟨29181357,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11263_0_0j0
  · exact n11263_0_0j1
  · exact n11263_0_0j2
  · exact n11263_0_0j3
  · exact n11263_0_0j4
  · exact n11263_0_0j5
  · exact n11263_0_0j6
  · exact n11263_0_0j7
  · exact n11263_0_0j8
  · exact n11263_0_0j9
  · exact n11263_0_0j10

theorem replayPart351 : CoversIndices AtomReplayed 11232 11264 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11232 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11232
  · intro h
    exact atomReplay11233
  · intro h
    exact atomReplay11234
  · intro h
    exact atomReplay11235
  · intro h
    exact atomReplay11236
  · intro h
    exact atomReplay11237
  · intro h
    exact atomReplay11238
  · intro h
    exact atomReplay11239
  · intro h
    exact atomReplay11240
  · intro h
    exact atomReplay11241
  · intro h
    exact atomReplay11242
  · intro h
    exact atomReplay11243
  · intro h
    exact atomReplay11244
  · intro h
    exact atomReplay11245
  · intro h
    exact atomReplay11246
  · intro h
    exact atomReplay11247
  · intro h
    exact atomReplay11248
  · intro h
    exact atomReplay11249
  · intro h
    exact atomReplay11250
  · intro h
    exact atomReplay11251
  · intro h
    exact atomReplay11252
  · intro h
    exact atomReplay11253
  · intro h
    exact atomReplay11254
  · intro h
    exact atomReplay11255
  · intro h
    exact atomReplay11256
  · intro h
    exact atomReplay11257
  · intro h
    exact atomReplay11258
  · intro h
    exact atomReplay11259
  · intro h
    exact atomReplay11260
  · intro h
    exact atomReplay11261
  · intro h
    exact atomReplay11262
  · intro h
    exact atomReplay11263
end Frankl.CertificateFeature
