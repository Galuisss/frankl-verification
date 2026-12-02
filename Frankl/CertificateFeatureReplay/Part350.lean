import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part350
import Frankl.CertificateFeatureReplay.Part348
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11200_0_0j0 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11200_0_0v (by simp) n11200_0_0t0
private theorem n11200_0_0j1 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11200_0_0v (by simp) n11200_0_0t1
private theorem n11200_0_0j2 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11200_0_0v (by simp) n11200_0_0t2
private theorem n11200_0_0j3 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11200_0_0v (by simp) n11200_0_0t3
private theorem n11200_0_0j5 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11200_0_0v (by simp) n11200_0_0t5
private theorem n11200_0_0j6 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11200_0_0v (fun _ => activeSpan139) n11200_0_0t6
private theorem n11200_0_0j7 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11200_0_0v (by simp) n11200_0_0t7
private theorem n11200_0_0j8 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11200_0_0v (by simp) n11200_0_0t8
private theorem n11200_0_0j9 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11200_0_0v (by simp) n11200_0_0t9
private theorem n11200_0_0j4 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11200_valid endpointValue11201_valid endpointPass11200_4
private theorem n11200_0_0j10 : SpanFeatureComponent (atomOwner ⟨11200,by decide⟩) 139 (⟨120113,172800,by decide,by decide⟩ : ℚ) (⟨98398307,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11200_valid endpointValue11201_valid endpointPass11200_10
theorem atomReplay11200 : Numerics.SpanFeatureBounds (atomOwner ⟨11200,by decide⟩) (atomSpan ⟨11200,by decide⟩) (atomLeft ⟨11200,by decide⟩) (atomRight ⟨11200,by decide⟩) := by
  have hs : atomSpan ⟨11200,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11200,by decide⟩ = (⟨120113,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11200,by decide⟩ = (⟨98398307,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11200_0_0j0
  · exact n11200_0_0j1
  · exact n11200_0_0j2
  · exact n11200_0_0j3
  · exact n11200_0_0j4
  · exact n11200_0_0j5
  · exact n11200_0_0j6
  · exact n11200_0_0j7
  · exact n11200_0_0j8
  · exact n11200_0_0j9
  · exact n11200_0_0j10
private theorem n11201_0_0j0 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11201_0_0v (by simp) n11201_0_0t0
private theorem n11201_0_0j1 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11201_0_0v (by simp) n11201_0_0t1
private theorem n11201_0_0j2 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11201_0_0v (by simp) n11201_0_0t2
private theorem n11201_0_0j3 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11201_0_0v (by simp) n11201_0_0t3
private theorem n11201_0_0j5 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11201_0_0v (by simp) n11201_0_0t5
private theorem n11201_0_0j6 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11201_0_0v (fun _ => activeSpan139) n11201_0_0t6
private theorem n11201_0_0j7 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11201_0_0v (by simp) n11201_0_0t7
private theorem n11201_0_0j8 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11201_0_0v (by simp) n11201_0_0t8
private theorem n11201_0_0j9 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11201_0_0v (by simp) n11201_0_0t9
private theorem n11201_0_0j4 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11201_valid endpointValue11202_valid endpointPass11201_4
private theorem n11201_0_0j10 : SpanFeatureComponent (atomOwner ⟨11201,by decide⟩) 139 (⟨98398307,141557760,by decide,by decide⟩ : ℚ) (⟨2277781,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11201_valid endpointValue11202_valid endpointPass11201_10
theorem atomReplay11201 : Numerics.SpanFeatureBounds (atomOwner ⟨11201,by decide⟩) (atomSpan ⟨11201,by decide⟩) (atomLeft ⟨11201,by decide⟩) (atomRight ⟨11201,by decide⟩) := by
  have hs : atomSpan ⟨11201,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11201,by decide⟩ = (⟨98398307,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11201,by decide⟩ = (⟨2277781,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11201_0_0j0
  · exact n11201_0_0j1
  · exact n11201_0_0j2
  · exact n11201_0_0j3
  · exact n11201_0_0j4
  · exact n11201_0_0j5
  · exact n11201_0_0j6
  · exact n11201_0_0j7
  · exact n11201_0_0j8
  · exact n11201_0_0j9
  · exact n11201_0_0j10
private theorem n11202_0_0j0 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11202_0_0v (by simp) n11202_0_0t0
private theorem n11202_0_0j1 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11202_0_0v (by simp) n11202_0_0t1
private theorem n11202_0_0j2 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11202_0_0v (by simp) n11202_0_0t2
private theorem n11202_0_0j3 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11202_0_0v (by simp) n11202_0_0t3
private theorem n11202_0_0j5 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11202_0_0v (by simp) n11202_0_0t5
private theorem n11202_0_0j6 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11202_0_0v (fun _ => activeSpan139) n11202_0_0t6
private theorem n11202_0_0j7 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11202_0_0v (by simp) n11202_0_0t7
private theorem n11202_0_0j8 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11202_0_0v (by simp) n11202_0_0t8
private theorem n11202_0_0j9 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11202_0_0v (by simp) n11202_0_0t9
private theorem n11202_0_0j4 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11202_valid endpointValue11203_valid endpointPass11202_4
private theorem n11202_0_0j10 : SpanFeatureComponent (atomOwner ⟨11202,by decide⟩) 139 (⟨2277781,3276800,by decide,by decide⟩ : ℚ) (⟨19680413,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11202_valid endpointValue11203_valid endpointPass11202_10
theorem atomReplay11202 : Numerics.SpanFeatureBounds (atomOwner ⟨11202,by decide⟩) (atomSpan ⟨11202,by decide⟩) (atomLeft ⟨11202,by decide⟩) (atomRight ⟨11202,by decide⟩) := by
  have hs : atomSpan ⟨11202,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11202,by decide⟩ = (⟨2277781,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11202,by decide⟩ = (⟨19680413,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11202_0_0j0
  · exact n11202_0_0j1
  · exact n11202_0_0j2
  · exact n11202_0_0j3
  · exact n11202_0_0j4
  · exact n11202_0_0j5
  · exact n11202_0_0j6
  · exact n11202_0_0j7
  · exact n11202_0_0j8
  · exact n11202_0_0j9
  · exact n11202_0_0j10
private theorem n11203_0_0j0 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11203_0_0v (by simp) n11203_0_0t0
private theorem n11203_0_0j1 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11203_0_0v (by simp) n11203_0_0t1
private theorem n11203_0_0j2 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11203_0_0v (by simp) n11203_0_0t2
private theorem n11203_0_0j3 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11203_0_0v (by simp) n11203_0_0t3
private theorem n11203_0_0j5 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11203_0_0v (by simp) n11203_0_0t5
private theorem n11203_0_0j6 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11203_0_0v (fun _ => activeSpan139) n11203_0_0t6
private theorem n11203_0_0j7 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11203_0_0v (by simp) n11203_0_0t7
private theorem n11203_0_0j8 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11203_0_0v (by simp) n11203_0_0t8
private theorem n11203_0_0j9 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11203_0_0v (by simp) n11203_0_0t9
private theorem n11203_0_0j4 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11203_valid endpointValue11204_valid endpointPass11203_4
private theorem n11203_0_0j10 : SpanFeatureComponent (atomOwner ⟨11203,by decide⟩) 139 (⟨19680413,28311552,by decide,by decide⟩ : ℚ) (⟨29156463,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11203_valid endpointValue11204_valid endpointPass11203_10
theorem atomReplay11203 : Numerics.SpanFeatureBounds (atomOwner ⟨11203,by decide⟩) (atomSpan ⟨11203,by decide⟩) (atomLeft ⟨11203,by decide⟩) (atomRight ⟨11203,by decide⟩) := by
  have hs : atomSpan ⟨11203,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11203,by decide⟩ = (⟨19680413,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11203,by decide⟩ = (⟨29156463,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11203_0_0j0
  · exact n11203_0_0j1
  · exact n11203_0_0j2
  · exact n11203_0_0j3
  · exact n11203_0_0j4
  · exact n11203_0_0j5
  · exact n11203_0_0j6
  · exact n11203_0_0j7
  · exact n11203_0_0j8
  · exact n11203_0_0j9
  · exact n11203_0_0j10
private theorem n11204_0_0j0 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11204_0_0v (by simp) n11204_0_0t0
private theorem n11204_0_0j1 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11204_0_0v (by simp) n11204_0_0t1
private theorem n11204_0_0j2 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11204_0_0v (by simp) n11204_0_0t2
private theorem n11204_0_0j3 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11204_0_0v (by simp) n11204_0_0t3
private theorem n11204_0_0j5 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11204_0_0v (by simp) n11204_0_0t5
private theorem n11204_0_0j6 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11204_0_0v (fun _ => activeSpan139) n11204_0_0t6
private theorem n11204_0_0j7 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11204_0_0v (by simp) n11204_0_0t7
private theorem n11204_0_0j8 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11204_0_0v (by simp) n11204_0_0t8
private theorem n11204_0_0j9 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11204_0_0v (by simp) n11204_0_0t9
private theorem n11204_0_0j4 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11204_valid endpointValue11205_valid endpointPass11204_4
private theorem n11204_0_0j10 : SpanFeatureComponent (atomOwner ⟨11204,by decide⟩) 139 (⟨29156463,41943040,by decide,by decide⟩ : ℚ) (⟨7687819,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11204_valid endpointValue11205_valid endpointPass11204_10
theorem atomReplay11204 : Numerics.SpanFeatureBounds (atomOwner ⟨11204,by decide⟩) (atomSpan ⟨11204,by decide⟩) (atomLeft ⟨11204,by decide⟩) (atomRight ⟨11204,by decide⟩) := by
  have hs : atomSpan ⟨11204,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11204,by decide⟩ = (⟨29156463,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11204,by decide⟩ = (⟨7687819,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11204_0_0j0
  · exact n11204_0_0j1
  · exact n11204_0_0j2
  · exact n11204_0_0j3
  · exact n11204_0_0j4
  · exact n11204_0_0j5
  · exact n11204_0_0j6
  · exact n11204_0_0j7
  · exact n11204_0_0j8
  · exact n11204_0_0j9
  · exact n11204_0_0j10
private theorem n11205_0_0j0 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11205_0_0v (by simp) n11205_0_0t0
private theorem n11205_0_0j1 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11205_0_0v (by simp) n11205_0_0t1
private theorem n11205_0_0j2 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11205_0_0v (by simp) n11205_0_0t2
private theorem n11205_0_0j3 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11205_0_0v (by simp) n11205_0_0t3
private theorem n11205_0_0j5 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11205_0_0v (by simp) n11205_0_0t5
private theorem n11205_0_0j6 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11205_0_0v (fun _ => activeSpan139) n11205_0_0t6
private theorem n11205_0_0j7 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11205_0_0v (by simp) n11205_0_0t7
private theorem n11205_0_0j8 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11205_0_0v (by simp) n11205_0_0t8
private theorem n11205_0_0j9 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11205_0_0v (by simp) n11205_0_0t9
private theorem n11205_0_0j4 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11205_valid endpointValue11206_valid endpointPass11205_4
private theorem n11205_0_0j10 : SpanFeatureComponent (atomOwner ⟨11205,by decide⟩) 139 (⟨7687819,11059200,by decide,by decide⟩ : ℚ) (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11205_valid endpointValue11206_valid endpointPass11205_10
theorem atomReplay11205 : Numerics.SpanFeatureBounds (atomOwner ⟨11205,by decide⟩) (atomSpan ⟨11205,by decide⟩) (atomLeft ⟨11205,by decide⟩) (atomRight ⟨11205,by decide⟩) := by
  have hs : atomSpan ⟨11205,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11205,by decide⟩ = (⟨7687819,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11205,by decide⟩ = (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11205_0_0j0
  · exact n11205_0_0j1
  · exact n11205_0_0j2
  · exact n11205_0_0j3
  · exact n11205_0_0j4
  · exact n11205_0_0j5
  · exact n11205_0_0j6
  · exact n11205_0_0j7
  · exact n11205_0_0j8
  · exact n11205_0_0j9
  · exact n11205_0_0j10
private theorem n11206_0_0j0 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11206_0_0v (by simp) n11206_0_0t0
private theorem n11206_0_0j1 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11206_0_0v (by simp) n11206_0_0t1
private theorem n11206_0_0j2 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11206_0_0v (by simp) n11206_0_0t2
private theorem n11206_0_0j3 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11206_0_0v (by simp) n11206_0_0t3
private theorem n11206_0_0j5 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11206_0_0v (by simp) n11206_0_0t5
private theorem n11206_0_0j6 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11206_0_0v (fun _ => activeSpan139) n11206_0_0t6
private theorem n11206_0_0j7 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11206_0_0v (by simp) n11206_0_0t7
private theorem n11206_0_0j8 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11206_0_0v (by simp) n11206_0_0t8
private theorem n11206_0_0j9 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11206_0_0v (by simp) n11206_0_0t9
private theorem n11206_0_0j4 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11206_valid endpointValue11207_valid endpointPass11206_4
private theorem n11206_0_0j10 : SpanFeatureComponent (atomOwner ⟨11206,by decide⟩) 139 (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) (⟨18223369,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11206_valid endpointValue11207_valid endpointPass11206_10
theorem atomReplay11206 : Numerics.SpanFeatureBounds (atomOwner ⟨11206,by decide⟩) (atomSpan ⟨11206,by decide⟩) (atomLeft ⟨11206,by decide⟩) (atomRight ⟨11206,by decide⟩) := by
  have hs : atomSpan ⟨11206,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11206,by decide⟩ = (⟨3936205063,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11206,by decide⟩ = (⟨18223369,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11206_0_0j0
  · exact n11206_0_0j1
  · exact n11206_0_0j2
  · exact n11206_0_0j3
  · exact n11206_0_0j4
  · exact n11206_0_0j5
  · exact n11206_0_0j6
  · exact n11206_0_0j7
  · exact n11206_0_0j8
  · exact n11206_0_0j9
  · exact n11206_0_0j10
private theorem n11207_0_0j0 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11207_0_0v (by simp) n11207_0_0t0
private theorem n11207_0_0j1 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11207_0_0v (by simp) n11207_0_0t1
private theorem n11207_0_0j2 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11207_0_0v (by simp) n11207_0_0t2
private theorem n11207_0_0j3 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11207_0_0v (by simp) n11207_0_0t3
private theorem n11207_0_0j5 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11207_0_0v (by simp) n11207_0_0t5
private theorem n11207_0_0j6 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11207_0_0v (fun _ => activeSpan139) n11207_0_0t6
private theorem n11207_0_0j7 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11207_0_0v (by simp) n11207_0_0t7
private theorem n11207_0_0j8 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11207_0_0v (by simp) n11207_0_0t8
private theorem n11207_0_0j9 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11207_0_0v (by simp) n11207_0_0t9
private theorem n11207_0_0j4 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11207_valid endpointValue11208_valid endpointPass11207_4
private theorem n11207_0_0j10 : SpanFeatureComponent (atomOwner ⟨11207,by decide⟩) 139 (⟨18223369,26214400,by decide,by decide⟩ : ℚ) (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11207_valid endpointValue11208_valid endpointPass11207_10
theorem atomReplay11207 : Numerics.SpanFeatureBounds (atomOwner ⟨11207,by decide⟩) (atomSpan ⟨11207,by decide⟩) (atomLeft ⟨11207,by decide⟩) (atomRight ⟨11207,by decide⟩) := by
  have hs : atomSpan ⟨11207,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11207,by decide⟩ = (⟨18223369,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11207,by decide⟩ = (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11207_0_0j0
  · exact n11207_0_0j1
  · exact n11207_0_0j2
  · exact n11207_0_0j3
  · exact n11207_0_0j4
  · exact n11207_0_0j5
  · exact n11207_0_0j6
  · exact n11207_0_0j7
  · exact n11207_0_0j8
  · exact n11207_0_0j9
  · exact n11207_0_0j10
private theorem n11208_0_0j0 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11208_0_0v (by simp) n11208_0_0t0
private theorem n11208_0_0j1 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11208_0_0v (by simp) n11208_0_0t1
private theorem n11208_0_0j2 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11208_0_0v (by simp) n11208_0_0t2
private theorem n11208_0_0j3 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11208_0_0v (by simp) n11208_0_0t3
private theorem n11208_0_0j5 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11208_0_0v (by simp) n11208_0_0t5
private theorem n11208_0_0j6 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11208_0_0v (fun _ => activeSpan139) n11208_0_0t6
private theorem n11208_0_0j7 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11208_0_0v (by simp) n11208_0_0t7
private theorem n11208_0_0j8 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11208_0_0v (by simp) n11208_0_0t8
private theorem n11208_0_0j9 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11208_0_0v (by simp) n11208_0_0t9
private theorem n11208_0_0j4 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11208_valid endpointValue11209_valid endpointPass11208_4
private theorem n11208_0_0j10 : SpanFeatureComponent (atomOwner ⟨11208,by decide⟩) 139 (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) (⟨12301049,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11208_valid endpointValue11209_valid endpointPass11208_10
theorem atomReplay11208 : Numerics.SpanFeatureBounds (atomOwner ⟨11208,by decide⟩) (atomSpan ⟨11208,by decide⟩) (atomLeft ⟨11208,by decide⟩) (atomRight ⟨11208,by decide⟩) := by
  have hs : atomSpan ⟨11208,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11208,by decide⟩ = (⟨787258249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11208,by decide⟩ = (⟨12301049,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11208_0_0j0
  · exact n11208_0_0j1
  · exact n11208_0_0j2
  · exact n11208_0_0j3
  · exact n11208_0_0j4
  · exact n11208_0_0j5
  · exact n11208_0_0j6
  · exact n11208_0_0j7
  · exact n11208_0_0j8
  · exact n11208_0_0j9
  · exact n11208_0_0j10
private theorem n11209_0_0j0 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11209_0_0v (by simp) n11209_0_0t0
private theorem n11209_0_0j1 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11209_0_0v (by simp) n11209_0_0t1
private theorem n11209_0_0j2 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11209_0_0v (by simp) n11209_0_0t2
private theorem n11209_0_0j3 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11209_0_0v (by simp) n11209_0_0t3
private theorem n11209_0_0j5 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11209_0_0v (by simp) n11209_0_0t5
private theorem n11209_0_0j6 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11209_0_0v (fun _ => activeSpan139) n11209_0_0t6
private theorem n11209_0_0j7 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11209_0_0v (by simp) n11209_0_0t7
private theorem n11209_0_0j8 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11209_0_0v (by simp) n11209_0_0t8
private theorem n11209_0_0j9 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11209_0_0v (by simp) n11209_0_0t9
private theorem n11209_0_0j4 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11209_valid endpointValue11210_valid endpointPass11209_4
private theorem n11209_0_0j10 : SpanFeatureComponent (atomOwner ⟨11209,by decide⟩) 139 (⟨12301049,17694720,by decide,by decide⟩ : ℚ) (⟨145791889,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11209_valid endpointValue11210_valid endpointPass11209_10
theorem atomReplay11209 : Numerics.SpanFeatureBounds (atomOwner ⟨11209,by decide⟩) (atomSpan ⟨11209,by decide⟩) (atomLeft ⟨11209,by decide⟩) (atomRight ⟨11209,by decide⟩) := by
  have hs : atomSpan ⟨11209,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11209,by decide⟩ = (⟨12301049,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11209,by decide⟩ = (⟨145791889,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11209_0_0j0
  · exact n11209_0_0j1
  · exact n11209_0_0j2
  · exact n11209_0_0j3
  · exact n11209_0_0j4
  · exact n11209_0_0j5
  · exact n11209_0_0j6
  · exact n11209_0_0j7
  · exact n11209_0_0j8
  · exact n11209_0_0j9
  · exact n11209_0_0j10
private theorem n11210_0_0j0 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11210_0_0v (by simp) n11210_0_0t0
private theorem n11210_0_0j1 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11210_0_0v (by simp) n11210_0_0t1
private theorem n11210_0_0j2 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11210_0_0v (by simp) n11210_0_0t2
private theorem n11210_0_0j3 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11210_0_0v (by simp) n11210_0_0t3
private theorem n11210_0_0j5 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11210_0_0v (by simp) n11210_0_0t5
private theorem n11210_0_0j6 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11210_0_0v (fun _ => activeSpan139) n11210_0_0t6
private theorem n11210_0_0j7 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11210_0_0v (by simp) n11210_0_0t7
private theorem n11210_0_0j8 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11210_0_0v (by simp) n11210_0_0t8
private theorem n11210_0_0j9 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11210_0_0v (by simp) n11210_0_0t9
private theorem n11210_0_0j4 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11210_valid endpointValue11211_valid endpointPass11210_4
private theorem n11210_0_0j10 : SpanFeatureComponent (atomOwner ⟨11210,by decide⟩) 139 (⟨145791889,209715200,by decide,by decide⟩ : ℚ) (⟨492053401,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11210_valid endpointValue11211_valid endpointPass11210_10
theorem atomReplay11210 : Numerics.SpanFeatureBounds (atomOwner ⟨11210,by decide⟩) (atomSpan ⟨11210,by decide⟩) (atomLeft ⟨11210,by decide⟩) (atomRight ⟨11210,by decide⟩) := by
  have hs : atomSpan ⟨11210,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11210,by decide⟩ = (⟨145791889,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11210,by decide⟩ = (⟨492053401,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11210_0_0j0
  · exact n11210_0_0j1
  · exact n11210_0_0j2
  · exact n11210_0_0j3
  · exact n11210_0_0j4
  · exact n11210_0_0j5
  · exact n11210_0_0j6
  · exact n11210_0_0j7
  · exact n11210_0_0j8
  · exact n11210_0_0j9
  · exact n11210_0_0j10
private theorem n11211_0_0j0 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11211_0_0v (by simp) n11211_0_0t0
private theorem n11211_0_0j1 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11211_0_0v (by simp) n11211_0_0t1
private theorem n11211_0_0j2 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11211_0_0v (by simp) n11211_0_0t2
private theorem n11211_0_0j3 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11211_0_0v (by simp) n11211_0_0t3
private theorem n11211_0_0j5 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11211_0_0v (by simp) n11211_0_0t5
private theorem n11211_0_0j6 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11211_0_0v (fun _ => activeSpan139) n11211_0_0t6
private theorem n11211_0_0j7 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11211_0_0v (by simp) n11211_0_0t7
private theorem n11211_0_0j8 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11211_0_0v (by simp) n11211_0_0t8
private theorem n11211_0_0j9 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11211_0_0v (by simp) n11211_0_0t9
private theorem n11211_0_0j4 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11211_valid endpointValue11212_valid endpointPass11211_4
private theorem n11211_0_0j10 : SpanFeatureComponent (atomOwner ⟨11211,by decide⟩) 139 (⟨492053401,707788800,by decide,by decide⟩ : ℚ) (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11211_valid endpointValue11212_valid endpointPass11211_10
theorem atomReplay11211 : Numerics.SpanFeatureBounds (atomOwner ⟨11211,by decide⟩) (atomSpan ⟨11211,by decide⟩) (atomLeft ⟨11211,by decide⟩) (atomRight ⟨11211,by decide⟩) := by
  have hs : atomSpan ⟨11211,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11211,by decide⟩ = (⟨492053401,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11211,by decide⟩ = (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11211_0_0j0
  · exact n11211_0_0j1
  · exact n11211_0_0j2
  · exact n11211_0_0j3
  · exact n11211_0_0j4
  · exact n11211_0_0j5
  · exact n11211_0_0j6
  · exact n11211_0_0j7
  · exact n11211_0_0j8
  · exact n11211_0_0j9
  · exact n11211_0_0j10
private theorem n11212_0_0j0 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11212_0_0v (by simp) n11212_0_0t0
private theorem n11212_0_0j1 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11212_0_0v (by simp) n11212_0_0t1
private theorem n11212_0_0j2 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11212_0_0v (by simp) n11212_0_0t2
private theorem n11212_0_0j3 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11212_0_0v (by simp) n11212_0_0t3
private theorem n11212_0_0j5 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11212_0_0v (by simp) n11212_0_0t5
private theorem n11212_0_0j6 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11212_0_0v (fun _ => activeSpan139) n11212_0_0t6
private theorem n11212_0_0j7 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11212_0_0v (by simp) n11212_0_0t7
private theorem n11212_0_0j8 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11212_0_0v (by simp) n11212_0_0t8
private theorem n11212_0_0j9 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11212_0_0v (by simp) n11212_0_0t9
private theorem n11212_0_0j4 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11212_valid endpointValue11213_valid endpointPass11212_4
private theorem n11212_0_0j10 : SpanFeatureComponent (atomOwner ⟨11212,by decide⟩) 139 (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) (⟨7119,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11212_valid endpointValue11213_valid endpointPass11212_10
theorem atomReplay11212 : Numerics.SpanFeatureBounds (atomOwner ⟨11212,by decide⟩) (atomSpan ⟨11212,by decide⟩) (atomLeft ⟨11212,by decide⟩) (atomRight ⟨11212,by decide⟩) := by
  have hs : atomSpan ⟨11212,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11212,by decide⟩ = (⟨3936474289,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11212,by decide⟩ = (⟨7119,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11212_0_0j0
  · exact n11212_0_0j1
  · exact n11212_0_0j2
  · exact n11212_0_0j3
  · exact n11212_0_0j4
  · exact n11212_0_0j5
  · exact n11212_0_0j6
  · exact n11212_0_0j7
  · exact n11212_0_0j8
  · exact n11212_0_0j9
  · exact n11212_0_0j10
private theorem n11213_0_0j0 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11213_0_0v (by simp) n11213_0_0t0
private theorem n11213_0_0j1 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11213_0_0v (by simp) n11213_0_0t1
private theorem n11213_0_0j2 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11213_0_0v (by simp) n11213_0_0t2
private theorem n11213_0_0j3 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11213_0_0v (by simp) n11213_0_0t3
private theorem n11213_0_0j5 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11213_0_0v (by simp) n11213_0_0t5
private theorem n11213_0_0j6 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11213_0_0v (fun _ => activeSpan139) n11213_0_0t6
private theorem n11213_0_0j7 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11213_0_0v (by simp) n11213_0_0t7
private theorem n11213_0_0j8 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11213_0_0v (by simp) n11213_0_0t8
private theorem n11213_0_0j9 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11213_0_0v (by simp) n11213_0_0t9
private theorem n11213_0_0j4 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11213_valid endpointValue11214_valid endpointPass11213_4
private theorem n11213_0_0j10 : SpanFeatureComponent (atomOwner ⟨11213,by decide⟩) 139 (⟨7119,10240,by decide,by decide⟩ : ℚ) (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11213_valid endpointValue11214_valid endpointPass11213_10
theorem atomReplay11213 : Numerics.SpanFeatureBounds (atomOwner ⟨11213,by decide⟩) (atomSpan ⟨11213,by decide⟩) (atomLeft ⟨11213,by decide⟩) (atomRight ⟨11213,by decide⟩) := by
  have hs : atomSpan ⟨11213,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11213,by decide⟩ = (⟨7119,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11213,by decide⟩ = (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11213_0_0j0
  · exact n11213_0_0j1
  · exact n11213_0_0j2
  · exact n11213_0_0j3
  · exact n11213_0_0j4
  · exact n11213_0_0j5
  · exact n11213_0_0j6
  · exact n11213_0_0j7
  · exact n11213_0_0j8
  · exact n11213_0_0j9
  · exact n11213_0_0j10
private theorem n11214_0_0j0 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11214_0_0v (by simp) n11214_0_0t0
private theorem n11214_0_0j1 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11214_0_0v (by simp) n11214_0_0t1
private theorem n11214_0_0j2 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11214_0_0v (by simp) n11214_0_0t2
private theorem n11214_0_0j3 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11214_0_0v (by simp) n11214_0_0t3
private theorem n11214_0_0j5 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11214_0_0v (by simp) n11214_0_0t5
private theorem n11214_0_0j6 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11214_0_0v (fun _ => activeSpan139) n11214_0_0t6
private theorem n11214_0_0j7 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11214_0_0v (by simp) n11214_0_0t7
private theorem n11214_0_0j8 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11214_0_0v (by simp) n11214_0_0t8
private theorem n11214_0_0j9 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11214_0_0v (by simp) n11214_0_0t9
private theorem n11214_0_0j4 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11214_valid endpointValue11215_valid endpointPass11214_4
private theorem n11214_0_0j10 : SpanFeatureComponent (atomOwner ⟨11214,by decide⟩) 139 (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) (⟨492077591,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11214_valid endpointValue11215_valid endpointPass11214_10
theorem atomReplay11214 : Numerics.SpanFeatureBounds (atomOwner ⟨11214,by decide⟩) (atomSpan ⟨11214,by decide⟩) (atomLeft ⟨11214,by decide⟩) (atomRight ⟨11214,by decide⟩) := by
  have hs : atomSpan ⟨11214,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11214,by decide⟩ = (⟨787314211,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11214,by decide⟩ = (⟨492077591,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11214_0_0j0
  · exact n11214_0_0j1
  · exact n11214_0_0j2
  · exact n11214_0_0j3
  · exact n11214_0_0j4
  · exact n11214_0_0j5
  · exact n11214_0_0j6
  · exact n11214_0_0j7
  · exact n11214_0_0j8
  · exact n11214_0_0j9
  · exact n11214_0_0j10
private theorem n11215_0_0j0 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11215_0_0v (by simp) n11215_0_0t0
private theorem n11215_0_0j1 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11215_0_0v (by simp) n11215_0_0t1
private theorem n11215_0_0j2 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11215_0_0v (by simp) n11215_0_0t2
private theorem n11215_0_0j3 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11215_0_0v (by simp) n11215_0_0t3
private theorem n11215_0_0j5 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11215_0_0v (by simp) n11215_0_0t5
private theorem n11215_0_0j6 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11215_0_0v (fun _ => activeSpan139) n11215_0_0t6
private theorem n11215_0_0j7 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11215_0_0v (by simp) n11215_0_0t7
private theorem n11215_0_0j8 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11215_0_0v (by simp) n11215_0_0t8
private theorem n11215_0_0j9 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11215_0_0v (by simp) n11215_0_0t9
private theorem n11215_0_0j4 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11215_valid endpointValue11216_valid endpointPass11215_4
private theorem n11215_0_0j10 : SpanFeatureComponent (atomOwner ⟨11215,by decide⟩) 139 (⟨492077591,707788800,by decide,by decide⟩ : ℚ) (⟨145802639,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11215_valid endpointValue11216_valid endpointPass11215_10
theorem atomReplay11215 : Numerics.SpanFeatureBounds (atomOwner ⟨11215,by decide⟩) (atomSpan ⟨11215,by decide⟩) (atomLeft ⟨11215,by decide⟩) (atomRight ⟨11215,by decide⟩) := by
  have hs : atomSpan ⟨11215,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11215,by decide⟩ = (⟨492077591,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11215,by decide⟩ = (⟨145802639,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11215_0_0j0
  · exact n11215_0_0j1
  · exact n11215_0_0j2
  · exact n11215_0_0j3
  · exact n11215_0_0j4
  · exact n11215_0_0j5
  · exact n11215_0_0j6
  · exact n11215_0_0j7
  · exact n11215_0_0j8
  · exact n11215_0_0j9
  · exact n11215_0_0j10
private theorem n11216_0_0j0 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11216_0_0v (by simp) n11216_0_0t0
private theorem n11216_0_0j1 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11216_0_0v (by simp) n11216_0_0t1
private theorem n11216_0_0j2 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11216_0_0v (by simp) n11216_0_0t2
private theorem n11216_0_0j3 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11216_0_0v (by simp) n11216_0_0t3
private theorem n11216_0_0j5 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11216_0_0v (by simp) n11216_0_0t5
private theorem n11216_0_0j6 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11216_0_0v (fun _ => activeSpan139) n11216_0_0t6
private theorem n11216_0_0j7 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11216_0_0v (by simp) n11216_0_0t7
private theorem n11216_0_0j8 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11216_0_0v (by simp) n11216_0_0t8
private theorem n11216_0_0j9 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11216_0_0v (by simp) n11216_0_0t9
private theorem n11216_0_0j4 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11216_valid endpointValue11217_valid endpointPass11216_4
private theorem n11216_0_0j10 : SpanFeatureComponent (atomOwner ⟨11216,by decide⟩) 139 (⟨145802639,209715200,by decide,by decide⟩ : ℚ) (⟨61511291,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11216_valid endpointValue11217_valid endpointPass11216_10
theorem atomReplay11216 : Numerics.SpanFeatureBounds (atomOwner ⟨11216,by decide⟩) (atomSpan ⟨11216,by decide⟩) (atomLeft ⟨11216,by decide⟩) (atomRight ⟨11216,by decide⟩) := by
  have hs : atomSpan ⟨11216,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11216,by decide⟩ = (⟨145802639,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11216,by decide⟩ = (⟨61511291,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11216_0_0j0
  · exact n11216_0_0j1
  · exact n11216_0_0j2
  · exact n11216_0_0j3
  · exact n11216_0_0j4
  · exact n11216_0_0j5
  · exact n11216_0_0j6
  · exact n11216_0_0j7
  · exact n11216_0_0j8
  · exact n11216_0_0j9
  · exact n11216_0_0j10
private theorem n11217_0_0j0 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11217_0_0v (by simp) n11217_0_0t0
private theorem n11217_0_0j1 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11217_0_0v (by simp) n11217_0_0t1
private theorem n11217_0_0j2 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11217_0_0v (by simp) n11217_0_0t2
private theorem n11217_0_0j3 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11217_0_0v (by simp) n11217_0_0t3
private theorem n11217_0_0j5 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11217_0_0v (by simp) n11217_0_0t5
private theorem n11217_0_0j6 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11217_0_0v (fun _ => activeSpan139) n11217_0_0t6
private theorem n11217_0_0j7 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11217_0_0v (by simp) n11217_0_0t7
private theorem n11217_0_0j8 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11217_0_0v (by simp) n11217_0_0t8
private theorem n11217_0_0j9 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11217_0_0v (by simp) n11217_0_0t9
private theorem n11217_0_0j4 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11217_valid endpointValue11218_valid endpointPass11217_4
private theorem n11217_0_0j10 : SpanFeatureComponent (atomOwner ⟨11217,by decide⟩) 139 (⟨61511291,88473600,by decide,by decide⟩ : ℚ) (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11217_valid endpointValue11218_valid endpointPass11217_10
theorem atomReplay11217 : Numerics.SpanFeatureBounds (atomOwner ⟨11217,by decide⟩) (atomSpan ⟨11217,by decide⟩) (atomLeft ⟨11217,by decide⟩) (atomRight ⟨11217,by decide⟩) := by
  have hs : atomSpan ⟨11217,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11217,by decide⟩ = (⟨61511291,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11217,by decide⟩ = (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11217_0_0j0
  · exact n11217_0_0j1
  · exact n11217_0_0j2
  · exact n11217_0_0j3
  · exact n11217_0_0j4
  · exact n11217_0_0j5
  · exact n11217_0_0j6
  · exact n11217_0_0j7
  · exact n11217_0_0j8
  · exact n11217_0_0j9
  · exact n11217_0_0j10
private theorem n11218_0_0j0 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11218_0_0v (by simp) n11218_0_0t0
private theorem n11218_0_0j1 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11218_0_0v (by simp) n11218_0_0t1
private theorem n11218_0_0j2 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11218_0_0v (by simp) n11218_0_0t2
private theorem n11218_0_0j3 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11218_0_0v (by simp) n11218_0_0t3
private theorem n11218_0_0j5 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11218_0_0v (by simp) n11218_0_0t5
private theorem n11218_0_0j6 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11218_0_0v (fun _ => activeSpan139) n11218_0_0t6
private theorem n11218_0_0j7 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11218_0_0v (by simp) n11218_0_0t7
private theorem n11218_0_0j8 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11218_0_0v (by simp) n11218_0_0t8
private theorem n11218_0_0j9 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11218_0_0v (by simp) n11218_0_0t9
private theorem n11218_0_0j4 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11218_valid endpointValue11219_valid endpointPass11218_4
private theorem n11218_0_0j10 : SpanFeatureComponent (atomOwner ⟨11218,by decide⟩) 139 (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) (⟨3645211,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11218_valid endpointValue11219_valid endpointPass11218_10
theorem atomReplay11218 : Numerics.SpanFeatureBounds (atomOwner ⟨11218,by decide⟩) (atomSpan ⟨11218,by decide⟩) (atomLeft ⟨11218,by decide⟩) (atomRight ⟨11218,by decide⟩) := by
  have hs : atomSpan ⟨11218,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11218,by decide⟩ = (⟨787354967,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11218,by decide⟩ = (⟨3645211,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11218_0_0j0
  · exact n11218_0_0j1
  · exact n11218_0_0j2
  · exact n11218_0_0j3
  · exact n11218_0_0j4
  · exact n11218_0_0j5
  · exact n11218_0_0j6
  · exact n11218_0_0j7
  · exact n11218_0_0j8
  · exact n11218_0_0j9
  · exact n11218_0_0j10
private theorem n11219_0_0j0 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11219_0_0v (by simp) n11219_0_0t0
private theorem n11219_0_0j1 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11219_0_0v (by simp) n11219_0_0t1
private theorem n11219_0_0j2 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11219_0_0v (by simp) n11219_0_0t2
private theorem n11219_0_0j3 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11219_0_0v (by simp) n11219_0_0t3
private theorem n11219_0_0j5 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11219_0_0v (by simp) n11219_0_0t5
private theorem n11219_0_0j6 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11219_0_0v (fun _ => activeSpan139) n11219_0_0t6
private theorem n11219_0_0j7 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11219_0_0v (by simp) n11219_0_0t7
private theorem n11219_0_0j8 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11219_0_0v (by simp) n11219_0_0t8
private theorem n11219_0_0j9 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11219_0_0v (by simp) n11219_0_0t9
private theorem n11219_0_0j4 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11219_valid endpointValue11220_valid endpointPass11219_4
private theorem n11219_0_0j10 : SpanFeatureComponent (atomOwner ⟨11219,by decide⟩) 139 (⟨3645211,5242880,by decide,by decide⟩ : ℚ) (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11219_valid endpointValue11220_valid endpointPass11219_10
theorem atomReplay11219 : Numerics.SpanFeatureBounds (atomOwner ⟨11219,by decide⟩) (atomSpan ⟨11219,by decide⟩) (atomLeft ⟨11219,by decide⟩) (atomRight ⟨11219,by decide⟩) := by
  have hs : atomSpan ⟨11219,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11219,by decide⟩ = (⟨3645211,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11219,by decide⟩ = (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11219_0_0j0
  · exact n11219_0_0j1
  · exact n11219_0_0j2
  · exact n11219_0_0j3
  · exact n11219_0_0j4
  · exact n11219_0_0j5
  · exact n11219_0_0j6
  · exact n11219_0_0j7
  · exact n11219_0_0j8
  · exact n11219_0_0j9
  · exact n11219_0_0j10
private theorem n11220_0_0j0 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11220_0_0v (by simp) n11220_0_0t0
private theorem n11220_0_0j1 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11220_0_0v (by simp) n11220_0_0t1
private theorem n11220_0_0j2 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11220_0_0v (by simp) n11220_0_0t2
private theorem n11220_0_0j3 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11220_0_0v (by simp) n11220_0_0t3
private theorem n11220_0_0j5 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11220_0_0v (by simp) n11220_0_0t5
private theorem n11220_0_0j6 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11220_0_0v (fun _ => activeSpan139) n11220_0_0t6
private theorem n11220_0_0j7 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11220_0_0v (by simp) n11220_0_0t7
private theorem n11220_0_0j8 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11220_0_0v (by simp) n11220_0_0t8
private theorem n11220_0_0j9 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11220_0_0v (by simp) n11220_0_0t9
private theorem n11220_0_0j4 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11220_valid endpointValue11221_valid endpointPass11220_4
private theorem n11220_0_0j10 : SpanFeatureComponent (atomOwner ⟨11220,by decide⟩) 139 (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) (⟨7689329,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11220_valid endpointValue11221_valid endpointPass11220_10
theorem atomReplay11220 : Numerics.SpanFeatureBounds (atomOwner ⟨11220,by decide⟩) (atomSpan ⟨11220,by decide⟩) (atomLeft ⟨11220,by decide⟩) (atomRight ⟨11220,by decide⟩) := by
  have hs : atomSpan ⟨11220,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11220,by decide⟩ = (⟨3936881753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11220,by decide⟩ = (⟨7689329,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11220_0_0j0
  · exact n11220_0_0j1
  · exact n11220_0_0j2
  · exact n11220_0_0j3
  · exact n11220_0_0j4
  · exact n11220_0_0j5
  · exact n11220_0_0j6
  · exact n11220_0_0j7
  · exact n11220_0_0j8
  · exact n11220_0_0j9
  · exact n11220_0_0j10
private theorem n11221_0_0j0 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11221_0_0v (by simp) n11221_0_0t0
private theorem n11221_0_0j1 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11221_0_0v (by simp) n11221_0_0t1
private theorem n11221_0_0j2 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11221_0_0v (by simp) n11221_0_0t2
private theorem n11221_0_0j3 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11221_0_0v (by simp) n11221_0_0t3
private theorem n11221_0_0j5 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11221_0_0v (by simp) n11221_0_0t5
private theorem n11221_0_0j6 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11221_0_0v (fun _ => activeSpan139) n11221_0_0t6
private theorem n11221_0_0j7 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11221_0_0v (by simp) n11221_0_0t7
private theorem n11221_0_0j8 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11221_0_0v (by simp) n11221_0_0t8
private theorem n11221_0_0j9 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11221_0_0v (by simp) n11221_0_0t9
private theorem n11221_0_0j4 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11221_valid endpointValue11222_valid endpointPass11221_4
private theorem n11221_0_0j10 : SpanFeatureComponent (atomOwner ⟨11221,by decide⟩) 139 (⟨7689329,11059200,by decide,by decide⟩ : ℚ) (⟨145814517,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11221_valid endpointValue11222_valid endpointPass11221_10
theorem atomReplay11221 : Numerics.SpanFeatureBounds (atomOwner ⟨11221,by decide⟩) (atomSpan ⟨11221,by decide⟩) (atomLeft ⟨11221,by decide⟩) (atomRight ⟨11221,by decide⟩) := by
  have hs : atomSpan ⟨11221,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11221,by decide⟩ = (⟨7689329,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11221,by decide⟩ = (⟨145814517,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11221_0_0j0
  · exact n11221_0_0j1
  · exact n11221_0_0j2
  · exact n11221_0_0j3
  · exact n11221_0_0j4
  · exact n11221_0_0j5
  · exact n11221_0_0j6
  · exact n11221_0_0j7
  · exact n11221_0_0j8
  · exact n11221_0_0j9
  · exact n11221_0_0j10
private theorem n11222_0_0j0 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11222_0_0v (by simp) n11222_0_0t0
private theorem n11222_0_0j1 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11222_0_0v (by simp) n11222_0_0t1
private theorem n11222_0_0j2 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11222_0_0v (by simp) n11222_0_0t2
private theorem n11222_0_0j3 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11222_0_0v (by simp) n11222_0_0t3
private theorem n11222_0_0j5 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11222_0_0v (by simp) n11222_0_0t5
private theorem n11222_0_0j6 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11222_0_0v (fun _ => activeSpan139) n11222_0_0t6
private theorem n11222_0_0j7 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11222_0_0v (by simp) n11222_0_0t7
private theorem n11222_0_0j8 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11222_0_0v (by simp) n11222_0_0t8
private theorem n11222_0_0j9 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11222_0_0v (by simp) n11222_0_0t9
private theorem n11222_0_0j4 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11222_valid endpointValue11223_valid endpointPass11222_4
private theorem n11222_0_0j10 : SpanFeatureComponent (atomOwner ⟨11222,by decide⟩) 139 (⟨145814517,209715200,by decide,by decide⟩ : ℚ) (⟨98426207,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11222_valid endpointValue11223_valid endpointPass11222_10
theorem atomReplay11222 : Numerics.SpanFeatureBounds (atomOwner ⟨11222,by decide⟩) (atomSpan ⟨11222,by decide⟩) (atomLeft ⟨11222,by decide⟩) (atomRight ⟨11222,by decide⟩) := by
  have hs : atomSpan ⟨11222,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11222,by decide⟩ = (⟨145814517,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11222,by decide⟩ = (⟨98426207,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11222_0_0j0
  · exact n11222_0_0j1
  · exact n11222_0_0j2
  · exact n11222_0_0j3
  · exact n11222_0_0j4
  · exact n11222_0_0j5
  · exact n11222_0_0j6
  · exact n11222_0_0j7
  · exact n11222_0_0j8
  · exact n11222_0_0j9
  · exact n11222_0_0j10
private theorem n11223_0_0j0 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11223_0_0v (by simp) n11223_0_0t0
private theorem n11223_0_0j1 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11223_0_0v (by simp) n11223_0_0t1
private theorem n11223_0_0j2 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11223_0_0v (by simp) n11223_0_0t2
private theorem n11223_0_0j3 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11223_0_0v (by simp) n11223_0_0t3
private theorem n11223_0_0j5 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11223_0_0v (by simp) n11223_0_0t5
private theorem n11223_0_0j6 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11223_0_0v (fun _ => activeSpan139) n11223_0_0t6
private theorem n11223_0_0j7 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11223_0_0v (by simp) n11223_0_0t7
private theorem n11223_0_0j8 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11223_0_0v (by simp) n11223_0_0t8
private theorem n11223_0_0j9 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11223_0_0v (by simp) n11223_0_0t9
private theorem n11223_0_0j4 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11223_valid endpointValue11224_valid endpointPass11223_4
private theorem n11223_0_0j10 : SpanFeatureComponent (atomOwner ⟨11223,by decide⟩) 139 (⟨98426207,141557760,by decide,by decide⟩ : ℚ) (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11223_valid endpointValue11224_valid endpointPass11223_10
theorem atomReplay11223 : Numerics.SpanFeatureBounds (atomOwner ⟨11223,by decide⟩) (atomSpan ⟨11223,by decide⟩) (atomLeft ⟨11223,by decide⟩) (atomRight ⟨11223,by decide⟩) := by
  have hs : atomSpan ⟨11223,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11223,by decide⟩ = (⟨98426207,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11223,by decide⟩ = (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11223_0_0j0
  · exact n11223_0_0j1
  · exact n11223_0_0j2
  · exact n11223_0_0j3
  · exact n11223_0_0j4
  · exact n11223_0_0j5
  · exact n11223_0_0j6
  · exact n11223_0_0j7
  · exact n11223_0_0j8
  · exact n11223_0_0j9
  · exact n11223_0_0j10
private theorem n11224_0_0j0 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11224_0_0v (by simp) n11224_0_0t0
private theorem n11224_0_0j1 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11224_0_0v (by simp) n11224_0_0t1
private theorem n11224_0_0j2 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11224_0_0v (by simp) n11224_0_0t2
private theorem n11224_0_0j3 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11224_0_0v (by simp) n11224_0_0t3
private theorem n11224_0_0j5 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11224_0_0v (by simp) n11224_0_0t5
private theorem n11224_0_0j6 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11224_0_0v (fun _ => activeSpan139) n11224_0_0t6
private theorem n11224_0_0j7 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11224_0_0v (by simp) n11224_0_0t7
private theorem n11224_0_0j8 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11224_0_0v (by simp) n11224_0_0t8
private theorem n11224_0_0j9 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11224_0_0v (by simp) n11224_0_0t9
private theorem n11224_0_0j4 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11224_valid endpointValue11225_valid endpointPass11224_4
private theorem n11224_0_0j10 : SpanFeatureComponent (atomOwner ⟨11224,by decide⟩) 139 (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) (⟨2278451,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11224_valid endpointValue11225_valid endpointPass11224_10
theorem atomReplay11224 : Numerics.SpanFeatureBounds (atomOwner ⟨11224,by decide⟩) (atomSpan ⟨11224,by decide⟩) (atomLeft ⟨11224,by decide⟩) (atomRight ⟨11224,by decide⟩) := by
  have hs : atomSpan ⟨11224,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11224,by decide⟩ = (⟨787421081,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11224,by decide⟩ = (⟨2278451,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11224_0_0j0
  · exact n11224_0_0j1
  · exact n11224_0_0j2
  · exact n11224_0_0j3
  · exact n11224_0_0j4
  · exact n11224_0_0j5
  · exact n11224_0_0j6
  · exact n11224_0_0j7
  · exact n11224_0_0j8
  · exact n11224_0_0j9
  · exact n11224_0_0j10
private theorem n11225_0_0j0 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11225_0_0v (by simp) n11225_0_0t0
private theorem n11225_0_0j1 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11225_0_0v (by simp) n11225_0_0t1
private theorem n11225_0_0j2 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11225_0_0v (by simp) n11225_0_0t2
private theorem n11225_0_0j3 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11225_0_0v (by simp) n11225_0_0t3
private theorem n11225_0_0j5 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11225_0_0v (by simp) n11225_0_0t5
private theorem n11225_0_0j6 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11225_0_0v (fun _ => activeSpan139) n11225_0_0t6
private theorem n11225_0_0j7 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11225_0_0v (by simp) n11225_0_0t7
private theorem n11225_0_0j8 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11225_0_0v (by simp) n11225_0_0t8
private theorem n11225_0_0j9 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11225_0_0v (by simp) n11225_0_0t9
private theorem n11225_0_0j4 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11225_valid endpointValue11226_valid endpointPass11225_4
private theorem n11225_0_0j10 : SpanFeatureComponent (atomOwner ⟨11225,by decide⟩) 139 (⟨2278451,3276800,by decide,by decide⟩ : ℚ) (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11225_valid endpointValue11226_valid endpointPass11225_10
theorem atomReplay11225 : Numerics.SpanFeatureBounds (atomOwner ⟨11225,by decide⟩) (atomSpan ⟨11225,by decide⟩) (atomLeft ⟨11225,by decide⟩) (atomRight ⟨11225,by decide⟩) := by
  have hs : atomSpan ⟨11225,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11225,by decide⟩ = (⟨2278451,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11225,by decide⟩ = (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11225_0_0j0
  · exact n11225_0_0j1
  · exact n11225_0_0j2
  · exact n11225_0_0j3
  · exact n11225_0_0j4
  · exact n11225_0_0j5
  · exact n11225_0_0j6
  · exact n11225_0_0j7
  · exact n11225_0_0j8
  · exact n11225_0_0j9
  · exact n11225_0_0j10
private theorem n11226_0_0j0 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11226_0_0v (by simp) n11226_0_0t0
private theorem n11226_0_0j1 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11226_0_0v (by simp) n11226_0_0t1
private theorem n11226_0_0j2 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11226_0_0v (by simp) n11226_0_0t2
private theorem n11226_0_0j3 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11226_0_0v (by simp) n11226_0_0t3
private theorem n11226_0_0j5 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11226_0_0v (by simp) n11226_0_0t5
private theorem n11226_0_0j6 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11226_0_0v (fun _ => activeSpan139) n11226_0_0t6
private theorem n11226_0_0j7 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11226_0_0v (by simp) n11226_0_0t7
private theorem n11226_0_0j8 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11226_0_0v (by simp) n11226_0_0t8
private theorem n11226_0_0j9 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11226_0_0v (by simp) n11226_0_0t9
private theorem n11226_0_0j4 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11226_valid endpointValue11227_valid endpointPass11226_4
private theorem n11226_0_0j10 : SpanFeatureComponent (atomOwner ⟨11226,by decide⟩) 139 (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) (⟨492160193,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11226_valid endpointValue11227_valid endpointPass11226_10
theorem atomReplay11226 : Numerics.SpanFeatureBounds (atomOwner ⟨11226,by decide⟩) (atomSpan ⟨11226,by decide⟩) (atomLeft ⟨11226,by decide⟩) (atomRight ⟨11226,by decide⟩) := by
  have hs : atomSpan ⟨11226,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11226,by decide⟩ = (⟨3937222043,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11226,by decide⟩ = (⟨492160193,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11226_0_0j0
  · exact n11226_0_0j1
  · exact n11226_0_0j2
  · exact n11226_0_0j3
  · exact n11226_0_0j4
  · exact n11226_0_0j5
  · exact n11226_0_0j6
  · exact n11226_0_0j7
  · exact n11226_0_0j8
  · exact n11226_0_0j9
  · exact n11226_0_0j10
private theorem n11227_0_0j0 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11227_0_0v (by simp) n11227_0_0t0
private theorem n11227_0_0j1 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11227_0_0v (by simp) n11227_0_0t1
private theorem n11227_0_0j2 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11227_0_0v (by simp) n11227_0_0t2
private theorem n11227_0_0j3 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11227_0_0v (by simp) n11227_0_0t3
private theorem n11227_0_0j5 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11227_0_0v (by simp) n11227_0_0t5
private theorem n11227_0_0j6 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11227_0_0v (fun _ => activeSpan139) n11227_0_0t6
private theorem n11227_0_0j7 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11227_0_0v (by simp) n11227_0_0t7
private theorem n11227_0_0j8 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11227_0_0v (by simp) n11227_0_0t8
private theorem n11227_0_0j9 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11227_0_0v (by simp) n11227_0_0t9
private theorem n11227_0_0j4 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11227_valid endpointValue11228_valid endpointPass11227_4
private theorem n11227_0_0j10 : SpanFeatureComponent (atomOwner ⟨11227,by decide⟩) 139 (⟨492160193,707788800,by decide,by decide⟩ : ℚ) (⟨5833099,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11227_valid endpointValue11228_valid endpointPass11227_10
theorem atomReplay11227 : Numerics.SpanFeatureBounds (atomOwner ⟨11227,by decide⟩) (atomSpan ⟨11227,by decide⟩) (atomLeft ⟨11227,by decide⟩) (atomRight ⟨11227,by decide⟩) := by
  have hs : atomSpan ⟨11227,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11227,by decide⟩ = (⟨492160193,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11227,by decide⟩ = (⟨5833099,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11227_0_0j0
  · exact n11227_0_0j1
  · exact n11227_0_0j2
  · exact n11227_0_0j3
  · exact n11227_0_0j4
  · exact n11227_0_0j5
  · exact n11227_0_0j6
  · exact n11227_0_0j7
  · exact n11227_0_0j8
  · exact n11227_0_0j9
  · exact n11227_0_0j10
private theorem n11228_0_0j0 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11228_0_0v (by simp) n11228_0_0t0
private theorem n11228_0_0j1 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11228_0_0v (by simp) n11228_0_0t1
private theorem n11228_0_0j2 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11228_0_0v (by simp) n11228_0_0t2
private theorem n11228_0_0j3 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11228_0_0v (by simp) n11228_0_0t3
private theorem n11228_0_0j5 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11228_0_0v (by simp) n11228_0_0t5
private theorem n11228_0_0j6 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11228_0_0v (fun _ => activeSpan139) n11228_0_0t6
private theorem n11228_0_0j7 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11228_0_0v (by simp) n11228_0_0t7
private theorem n11228_0_0j8 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11228_0_0v (by simp) n11228_0_0t8
private theorem n11228_0_0j9 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11228_0_0v (by simp) n11228_0_0t9
private theorem n11228_0_0j4 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11228_valid endpointValue11229_valid endpointPass11228_4
private theorem n11228_0_0j10 : SpanFeatureComponent (atomOwner ⟨11228,by decide⟩) 139 (⟨5833099,8388608,by decide,by decide⟩ : ℚ) (⟨751,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11228_valid endpointValue11229_valid endpointPass11228_10
theorem atomReplay11228 : Numerics.SpanFeatureBounds (atomOwner ⟨11228,by decide⟩) (atomSpan ⟨11228,by decide⟩) (atomLeft ⟨11228,by decide⟩) (atomRight ⟨11228,by decide⟩) := by
  have hs : atomSpan ⟨11228,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11228,by decide⟩ = (⟨5833099,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11228,by decide⟩ = (⟨751,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11228_0_0j0
  · exact n11228_0_0j1
  · exact n11228_0_0j2
  · exact n11228_0_0j3
  · exact n11228_0_0j4
  · exact n11228_0_0j5
  · exact n11228_0_0j6
  · exact n11228_0_0j7
  · exact n11228_0_0j8
  · exact n11228_0_0j9
  · exact n11228_0_0j10
private theorem n11229_0_0j0 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11229_0_0v (by simp) n11229_0_0t0
private theorem n11229_0_0j1 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11229_0_0v (by simp) n11229_0_0t1
private theorem n11229_0_0j2 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11229_0_0v (by simp) n11229_0_0t2
private theorem n11229_0_0j3 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11229_0_0v (by simp) n11229_0_0t3
private theorem n11229_0_0j5 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11229_0_0v (by simp) n11229_0_0t5
private theorem n11229_0_0j6 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11229_0_0v (fun _ => activeSpan139) n11229_0_0t6
private theorem n11229_0_0j7 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11229_0_0v (by simp) n11229_0_0t7
private theorem n11229_0_0j8 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11229_0_0v (by simp) n11229_0_0t8
private theorem n11229_0_0j9 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11229_0_0v (by simp) n11229_0_0t9
private theorem n11229_0_0j4 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11229_valid endpointValue11230_valid endpointPass11229_4
private theorem n11229_0_0j10 : SpanFeatureComponent (atomOwner ⟨11229,by decide⟩) 139 (⟨751,1080,by decide,by decide⟩ : ℚ) (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11229_valid endpointValue11230_valid endpointPass11229_10
theorem atomReplay11229 : Numerics.SpanFeatureBounds (atomOwner ⟨11229,by decide⟩) (atomSpan ⟨11229,by decide⟩) (atomLeft ⟨11229,by decide⟩) (atomRight ⟨11229,by decide⟩) := by
  have hs : atomSpan ⟨11229,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11229,by decide⟩ = (⟨751,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11229,by decide⟩ = (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11229_0_0j0
  · exact n11229_0_0j1
  · exact n11229_0_0j2
  · exact n11229_0_0j3
  · exact n11229_0_0j4
  · exact n11229_0_0j5
  · exact n11229_0_0j6
  · exact n11229_0_0j7
  · exact n11229_0_0j8
  · exact n11229_0_0j9
  · exact n11229_0_0j10
private theorem n11230_0_0j0 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11230_0_0v (by simp) n11230_0_0t0
private theorem n11230_0_0j1 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11230_0_0v (by simp) n11230_0_0t1
private theorem n11230_0_0j2 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11230_0_0v (by simp) n11230_0_0t2
private theorem n11230_0_0j3 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11230_0_0v (by simp) n11230_0_0t3
private theorem n11230_0_0j5 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11230_0_0v (by simp) n11230_0_0t5
private theorem n11230_0_0j6 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11230_0_0v (fun _ => activeSpan139) n11230_0_0t6
private theorem n11230_0_0j7 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11230_0_0v (by simp) n11230_0_0t7
private theorem n11230_0_0j8 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11230_0_0v (by simp) n11230_0_0t8
private theorem n11230_0_0j9 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11230_0_0v (by simp) n11230_0_0t9
private theorem n11230_0_0j4 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11230_valid endpointValue11231_valid endpointPass11230_4
private theorem n11230_0_0j10 : SpanFeatureComponent (atomOwner ⟨11230,by decide⟩) 139 (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) (⟨18229293,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11230_valid endpointValue11231_valid endpointPass11230_10
theorem atomReplay11230 : Numerics.SpanFeatureBounds (atomOwner ⟨11230,by decide⟩) (atomSpan ⟨11230,by decide⟩) (atomLeft ⟨11230,by decide⟩) (atomRight ⟨11230,by decide⟩) := by
  have hs : atomSpan ⟨11230,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11230,by decide⟩ = (⟨3937464703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11230,by decide⟩ = (⟨18229293,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11230_0_0j0
  · exact n11230_0_0j1
  · exact n11230_0_0j2
  · exact n11230_0_0j3
  · exact n11230_0_0j4
  · exact n11230_0_0j5
  · exact n11230_0_0j6
  · exact n11230_0_0j7
  · exact n11230_0_0j8
  · exact n11230_0_0j9
  · exact n11230_0_0j10
private theorem n11231_0_0j0 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11231_0_0v (by simp) n11231_0_0t0
private theorem n11231_0_0j1 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11231_0_0v (by simp) n11231_0_0t1
private theorem n11231_0_0j2 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11231_0_0v (by simp) n11231_0_0t2
private theorem n11231_0_0j3 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11231_0_0v (by simp) n11231_0_0t3
private theorem n11231_0_0j5 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11231_0_0v (by simp) n11231_0_0t5
private theorem n11231_0_0j6 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11231_0_0v (fun _ => activeSpan139) n11231_0_0t6
private theorem n11231_0_0j7 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11231_0_0v (by simp) n11231_0_0t7
private theorem n11231_0_0j8 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11231_0_0v (by simp) n11231_0_0t8
private theorem n11231_0_0j9 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11231_0_0v (by simp) n11231_0_0t9
private theorem n11231_0_0j4 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11231_valid endpointValue11232_valid endpointPass11231_4
private theorem n11231_0_0j10 : SpanFeatureComponent (atomOwner ⟨11231,by decide⟩) 139 (⟨18229293,26214400,by decide,by decide⟩ : ℚ) (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11231_valid endpointValue11232_valid endpointPass11231_10
theorem atomReplay11231 : Numerics.SpanFeatureBounds (atomOwner ⟨11231,by decide⟩) (atomSpan ⟨11231,by decide⟩) (atomLeft ⟨11231,by decide⟩) (atomRight ⟨11231,by decide⟩) := by
  have hs : atomSpan ⟨11231,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11231,by decide⟩ = (⟨18229293,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11231,by decide⟩ = (⟨3937590629,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11231_0_0j0
  · exact n11231_0_0j1
  · exact n11231_0_0j2
  · exact n11231_0_0j3
  · exact n11231_0_0j4
  · exact n11231_0_0j5
  · exact n11231_0_0j6
  · exact n11231_0_0j7
  · exact n11231_0_0j8
  · exact n11231_0_0j9
  · exact n11231_0_0j10

theorem replayPart350 : CoversIndices AtomReplayed 11200 11232 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11200 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11200
  · intro h
    exact atomReplay11201
  · intro h
    exact atomReplay11202
  · intro h
    exact atomReplay11203
  · intro h
    exact atomReplay11204
  · intro h
    exact atomReplay11205
  · intro h
    exact atomReplay11206
  · intro h
    exact atomReplay11207
  · intro h
    exact atomReplay11208
  · intro h
    exact atomReplay11209
  · intro h
    exact atomReplay11210
  · intro h
    exact atomReplay11211
  · intro h
    exact atomReplay11212
  · intro h
    exact atomReplay11213
  · intro h
    exact atomReplay11214
  · intro h
    exact atomReplay11215
  · intro h
    exact atomReplay11216
  · intro h
    exact atomReplay11217
  · intro h
    exact atomReplay11218
  · intro h
    exact atomReplay11219
  · intro h
    exact atomReplay11220
  · intro h
    exact atomReplay11221
  · intro h
    exact atomReplay11222
  · intro h
    exact atomReplay11223
  · intro h
    exact atomReplay11224
  · intro h
    exact atomReplay11225
  · intro h
    exact atomReplay11226
  · intro h
    exact atomReplay11227
  · intro h
    exact atomReplay11228
  · intro h
    exact atomReplay11229
  · intro h
    exact atomReplay11230
  · intro h
    exact atomReplay11231
end Frankl.CertificateFeature
