import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part225
import Frankl.CertificateFeatureReplay.Part223
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7200_0_0j0 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7200_0_0v (by simp) n7200_0_0t0
private theorem n7200_0_0j1 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7200_0_0v (by simp) n7200_0_0t1
private theorem n7200_0_0j2 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7200_0_0v (by simp) n7200_0_0t2
private theorem n7200_0_0j3 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7200_0_0v (by simp) n7200_0_0t3
private theorem n7200_0_0j5 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7200_0_0v (by simp) n7200_0_0t5
private theorem n7200_0_0j6 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7200_0_0v (fun _ => activeSpan131) n7200_0_0t6
private theorem n7200_0_0j7 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7200_0_0v (by simp) n7200_0_0t7
private theorem n7200_0_0j8 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7200_0_0v (by simp) n7200_0_0t8
private theorem n7200_0_0j9 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7200_0_0v (by simp) n7200_0_0t9
private theorem n7200_0_0j4 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7200_valid endpointValue7201_valid endpointPass7200_4
private theorem n7200_0_0j10 : SpanFeatureComponent (atomOwner ⟨7200,by decide⟩) 131 (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7200_valid endpointValue7201_valid endpointPass7200_10
theorem atomReplay7200 : Numerics.SpanFeatureBounds (atomOwner ⟨7200,by decide⟩) (atomSpan ⟨7200,by decide⟩) (atomLeft ⟨7200,by decide⟩) (atomRight ⟨7200,by decide⟩) := by
  have hs : atomSpan ⟨7200,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7200,by decide⟩ = (⟨1104959561,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7200,by decide⟩ = (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7200_0_0j0
  · exact n7200_0_0j1
  · exact n7200_0_0j2
  · exact n7200_0_0j3
  · exact n7200_0_0j4
  · exact n7200_0_0j5
  · exact n7200_0_0j6
  · exact n7200_0_0j7
  · exact n7200_0_0j8
  · exact n7200_0_0j9
  · exact n7200_0_0j10
private theorem n7201_0_0j0 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7201_0_0v (by simp) n7201_0_0t0
private theorem n7201_0_0j1 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7201_0_0v (by simp) n7201_0_0t1
private theorem n7201_0_0j2 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7201_0_0v (by simp) n7201_0_0t2
private theorem n7201_0_0j3 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7201_0_0v (by simp) n7201_0_0t3
private theorem n7201_0_0j5 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7201_0_0v (by simp) n7201_0_0t5
private theorem n7201_0_0j6 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7201_0_0v (fun _ => activeSpan131) n7201_0_0t6
private theorem n7201_0_0j7 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7201_0_0v (by simp) n7201_0_0t7
private theorem n7201_0_0j8 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7201_0_0v (by simp) n7201_0_0t8
private theorem n7201_0_0j9 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7201_0_0v (by simp) n7201_0_0t9
private theorem n7201_0_0j4 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7201_valid endpointValue7202_valid endpointPass7201_4
private theorem n7201_0_0j10 : SpanFeatureComponent (atomOwner ⟨7201,by decide⟩) 131 (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7201_valid endpointValue7202_valid endpointPass7201_10
theorem atomReplay7201 : Numerics.SpanFeatureBounds (atomOwner ⟨7201,by decide⟩) (atomSpan ⟨7201,by decide⟩) (atomLeft ⟨7201,by decide⟩) (atomRight ⟨7201,by decide⟩) := by
  have hs : atomSpan ⟨7201,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7201,by decide⟩ = (⟨3729288637,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7201,by decide⟩ = (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7201_0_0j0
  · exact n7201_0_0j1
  · exact n7201_0_0j2
  · exact n7201_0_0j3
  · exact n7201_0_0j4
  · exact n7201_0_0j5
  · exact n7201_0_0j6
  · exact n7201_0_0j7
  · exact n7201_0_0j8
  · exact n7201_0_0j9
  · exact n7201_0_0j10
private theorem n7202_0_0j0 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7202_0_0v (by simp) n7202_0_0t0
private theorem n7202_0_0j1 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7202_0_0v (by simp) n7202_0_0t1
private theorem n7202_0_0j2 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7202_0_0v (by simp) n7202_0_0t2
private theorem n7202_0_0j3 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7202_0_0v (by simp) n7202_0_0t3
private theorem n7202_0_0j5 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7202_0_0v (by simp) n7202_0_0t5
private theorem n7202_0_0j6 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7202_0_0v (fun _ => activeSpan131) n7202_0_0t6
private theorem n7202_0_0j7 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7202_0_0v (by simp) n7202_0_0t7
private theorem n7202_0_0j8 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7202_0_0v (by simp) n7202_0_0t8
private theorem n7202_0_0j9 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7202_0_0v (by simp) n7202_0_0t9
private theorem n7202_0_0j4 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7202_valid endpointValue7203_valid endpointPass7202_4
private theorem n7202_0_0j10 : SpanFeatureComponent (atomOwner ⟨7202,by decide⟩) 131 (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) (⟨2158211,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7202_valid endpointValue7203_valid endpointPass7202_10
theorem atomReplay7202 : Numerics.SpanFeatureBounds (atomOwner ⟨7202,by decide⟩) (atomSpan ⟨7202,by decide⟩) (atomLeft ⟨7202,by decide⟩) (atomRight ⟨7202,by decide⟩) := by
  have hs : atomSpan ⟨7202,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7202,by decide⟩ = (⟨29834709337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7202,by decide⟩ = (⟨2158211,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7202_0_0j0
  · exact n7202_0_0j1
  · exact n7202_0_0j2
  · exact n7202_0_0j3
  · exact n7202_0_0j4
  · exact n7202_0_0j5
  · exact n7202_0_0j6
  · exact n7202_0_0j7
  · exact n7202_0_0j8
  · exact n7202_0_0j9
  · exact n7202_0_0j10
private theorem n7203_0_0j0 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7203_0_0v (by simp) n7203_0_0t0
private theorem n7203_0_0j1 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7203_0_0v (by simp) n7203_0_0t1
private theorem n7203_0_0j2 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7203_0_0v (by simp) n7203_0_0t2
private theorem n7203_0_0j3 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7203_0_0v (by simp) n7203_0_0t3
private theorem n7203_0_0j5 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7203_0_0v (by simp) n7203_0_0t5
private theorem n7203_0_0j6 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7203_0_0v (fun _ => activeSpan131) n7203_0_0t6
private theorem n7203_0_0j7 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7203_0_0v (by simp) n7203_0_0t7
private theorem n7203_0_0j8 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7203_0_0v (by simp) n7203_0_0t8
private theorem n7203_0_0j9 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7203_0_0v (by simp) n7203_0_0t9
private theorem n7203_0_0j4 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7203_valid endpointValue7204_valid endpointPass7203_4
private theorem n7203_0_0j10 : SpanFeatureComponent (atomOwner ⟨7203,by decide⟩) 131 (⟨2158211,3276800,by decide,by decide⟩ : ℚ) (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7203_valid endpointValue7204_valid endpointPass7203_10
theorem atomReplay7203 : Numerics.SpanFeatureBounds (atomOwner ⟨7203,by decide⟩) (atomSpan ⟨7203,by decide⟩) (atomLeft ⟨7203,by decide⟩) (atomRight ⟨7203,by decide⟩) := by
  have hs : atomSpan ⟨7203,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7203,by decide⟩ = (⟨2158211,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7203,by decide⟩ = (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7203_0_0j0
  · exact n7203_0_0j1
  · exact n7203_0_0j2
  · exact n7203_0_0j3
  · exact n7203_0_0j4
  · exact n7203_0_0j5
  · exact n7203_0_0j6
  · exact n7203_0_0j7
  · exact n7203_0_0j8
  · exact n7203_0_0j9
  · exact n7203_0_0j10
private theorem n7204_0_0j0 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7204_0_0v (by simp) n7204_0_0t0
private theorem n7204_0_0j1 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7204_0_0v (by simp) n7204_0_0t1
private theorem n7204_0_0j2 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7204_0_0v (by simp) n7204_0_0t2
private theorem n7204_0_0j3 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7204_0_0v (by simp) n7204_0_0t3
private theorem n7204_0_0j5 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7204_0_0v (by simp) n7204_0_0t5
private theorem n7204_0_0j6 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7204_0_0v (fun _ => activeSpan131) n7204_0_0t6
private theorem n7204_0_0j7 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7204_0_0v (by simp) n7204_0_0t7
private theorem n7204_0_0j8 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7204_0_0v (by simp) n7204_0_0t8
private theorem n7204_0_0j9 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7204_0_0v (by simp) n7204_0_0t9
private theorem n7204_0_0j4 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7204_valid endpointValue7205_valid endpointPass7204_4
private theorem n7204_0_0j10 : SpanFeatureComponent (atomOwner ⟨7204,by decide⟩) 131 (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7204_valid endpointValue7205_valid endpointPass7204_10
theorem atomReplay7204 : Numerics.SpanFeatureBounds (atomOwner ⟨7204,by decide⟩) (atomSpan ⟨7204,by decide⟩) (atomLeft ⟨7204,by decide⟩) (atomRight ⟨7204,by decide⟩) := by
  have hs : atomSpan ⟨7204,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7204,by decide⟩ = (⟨29835507671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7204,by decide⟩ = (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7204_0_0j0
  · exact n7204_0_0j1
  · exact n7204_0_0j2
  · exact n7204_0_0j3
  · exact n7204_0_0j4
  · exact n7204_0_0j5
  · exact n7204_0_0j6
  · exact n7204_0_0j7
  · exact n7204_0_0j8
  · exact n7204_0_0j9
  · exact n7204_0_0j10
private theorem n7205_0_0j0 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7205_0_0v (by simp) n7205_0_0t0
private theorem n7205_0_0j1 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7205_0_0v (by simp) n7205_0_0t1
private theorem n7205_0_0j2 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7205_0_0v (by simp) n7205_0_0t2
private theorem n7205_0_0j3 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7205_0_0v (by simp) n7205_0_0t3
private theorem n7205_0_0j5 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7205_0_0v (by simp) n7205_0_0t5
private theorem n7205_0_0j6 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7205_0_0v (fun _ => activeSpan131) n7205_0_0t6
private theorem n7205_0_0j7 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7205_0_0v (by simp) n7205_0_0t7
private theorem n7205_0_0j8 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7205_0_0v (by simp) n7205_0_0t8
private theorem n7205_0_0j9 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7205_0_0v (by simp) n7205_0_0t9
private theorem n7205_0_0j4 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7205_valid endpointValue7206_valid endpointPass7205_4
private theorem n7205_0_0j10 : SpanFeatureComponent (atomOwner ⟨7205,by decide⟩) 131 (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7205_valid endpointValue7206_valid endpointPass7205_10
theorem atomReplay7205 : Numerics.SpanFeatureBounds (atomOwner ⟨7205,by decide⟩) (atomSpan ⟨7205,by decide⟩) (atomLeft ⟨7205,by decide⟩) (atomRight ⟨7205,by decide⟩) := by
  have hs : atomSpan ⟨7205,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7205,by decide⟩ = (⟨3729488219,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7205,by decide⟩ = (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7205_0_0j0
  · exact n7205_0_0j1
  · exact n7205_0_0j2
  · exact n7205_0_0j3
  · exact n7205_0_0j4
  · exact n7205_0_0j5
  · exact n7205_0_0j6
  · exact n7205_0_0j7
  · exact n7205_0_0j8
  · exact n7205_0_0j9
  · exact n7205_0_0j10
private theorem n7206_0_0j0 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7206_0_0v (by simp) n7206_0_0t0
private theorem n7206_0_0j1 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7206_0_0v (by simp) n7206_0_0t1
private theorem n7206_0_0j2 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7206_0_0v (by simp) n7206_0_0t2
private theorem n7206_0_0j3 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7206_0_0v (by simp) n7206_0_0t3
private theorem n7206_0_0j5 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7206_0_0v (by simp) n7206_0_0t5
private theorem n7206_0_0j6 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7206_0_0v (fun _ => activeSpan131) n7206_0_0t6
private theorem n7206_0_0j7 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7206_0_0v (by simp) n7206_0_0t7
private theorem n7206_0_0j8 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7206_0_0v (by simp) n7206_0_0t8
private theorem n7206_0_0j9 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7206_0_0v (by simp) n7206_0_0t9
private theorem n7206_0_0j4 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7206_valid endpointValue7207_valid endpointPass7206_4
private theorem n7206_0_0j10 : SpanFeatureComponent (atomOwner ⟨7206,by decide⟩) 131 (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) (⟨466198433,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7206_valid endpointValue7207_valid endpointPass7206_10
theorem atomReplay7206 : Numerics.SpanFeatureBounds (atomOwner ⟨7206,by decide⟩) (atomSpan ⟨7206,by decide⟩) (atomLeft ⟨7206,by decide⟩) (atomRight ⟨7206,by decide⟩) := by
  have hs : atomSpan ⟨7206,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7206,by decide⟩ = (⟨1105048263,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7206,by decide⟩ = (⟨466198433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7206_0_0j0
  · exact n7206_0_0j1
  · exact n7206_0_0j2
  · exact n7206_0_0j3
  · exact n7206_0_0j4
  · exact n7206_0_0j5
  · exact n7206_0_0j6
  · exact n7206_0_0j7
  · exact n7206_0_0j8
  · exact n7206_0_0j9
  · exact n7206_0_0j10
private theorem n7207_0_0j0 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7207_0_0v (by simp) n7207_0_0t0
private theorem n7207_0_0j1 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7207_0_0v (by simp) n7207_0_0t1
private theorem n7207_0_0j2 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7207_0_0v (by simp) n7207_0_0t2
private theorem n7207_0_0j3 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7207_0_0v (by simp) n7207_0_0t3
private theorem n7207_0_0j5 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7207_0_0v (by simp) n7207_0_0t5
private theorem n7207_0_0j6 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7207_0_0v (fun _ => activeSpan131) n7207_0_0t6
private theorem n7207_0_0j7 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7207_0_0v (by simp) n7207_0_0t7
private theorem n7207_0_0j8 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7207_0_0v (by simp) n7207_0_0t8
private theorem n7207_0_0j9 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7207_0_0v (by simp) n7207_0_0t9
private theorem n7207_0_0j4 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7207_valid endpointValue7208_valid endpointPass7207_4
private theorem n7207_0_0j10 : SpanFeatureComponent (atomOwner ⟨7207,by decide⟩) 131 (⟨466198433,707788800,by decide,by decide⟩ : ℚ) (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7207_valid endpointValue7208_valid endpointPass7207_10
theorem atomReplay7207 : Numerics.SpanFeatureBounds (atomOwner ⟨7207,by decide⟩) (atomSpan ⟨7207,by decide⟩) (atomLeft ⟨7207,by decide⟩) (atomRight ⟨7207,by decide⟩) := by
  have hs : atomSpan ⟨7207,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7207,by decide⟩ = (⟨466198433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7207,by decide⟩ = (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7207_0_0j0
  · exact n7207_0_0j1
  · exact n7207_0_0j2
  · exact n7207_0_0j3
  · exact n7207_0_0j4
  · exact n7207_0_0j5
  · exact n7207_0_0j6
  · exact n7207_0_0j7
  · exact n7207_0_0j8
  · exact n7207_0_0j9
  · exact n7207_0_0j10
private theorem n7208_0_0j0 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7208_0_0v (by simp) n7208_0_0t0
private theorem n7208_0_0j1 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7208_0_0v (by simp) n7208_0_0t1
private theorem n7208_0_0j2 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7208_0_0v (by simp) n7208_0_0t2
private theorem n7208_0_0j3 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7208_0_0v (by simp) n7208_0_0t3
private theorem n7208_0_0j5 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7208_0_0v (by simp) n7208_0_0t5
private theorem n7208_0_0j6 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7208_0_0v (fun _ => activeSpan131) n7208_0_0t6
private theorem n7208_0_0j7 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7208_0_0v (by simp) n7208_0_0t7
private theorem n7208_0_0j8 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7208_0_0v (by simp) n7208_0_0t8
private theorem n7208_0_0j9 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7208_0_0v (by simp) n7208_0_0t9
private theorem n7208_0_0j4 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7208_valid endpointValue7209_valid endpointPass7208_4
private theorem n7208_0_0j10 : SpanFeatureComponent (atomOwner ⟨7208,by decide⟩) 131 (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) (⟨138136531,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7208_valid endpointValue7209_valid endpointPass7208_10
theorem atomReplay7208 : Numerics.SpanFeatureBounds (atomOwner ⟨7208,by decide⟩) (atomSpan ⟨7208,by decide⟩) (atomLeft ⟨7208,by decide⟩) (atomRight ⟨7208,by decide⟩) := by
  have hs : atomSpan ⟨7208,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7208,by decide⟩ = (⟨29837095579,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7208,by decide⟩ = (⟨138136531,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7208_0_0j0
  · exact n7208_0_0j1
  · exact n7208_0_0j2
  · exact n7208_0_0j3
  · exact n7208_0_0j4
  · exact n7208_0_0j5
  · exact n7208_0_0j6
  · exact n7208_0_0j7
  · exact n7208_0_0j8
  · exact n7208_0_0j9
  · exact n7208_0_0j10
private theorem n7209_0_0j0 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7209_0_0v (by simp) n7209_0_0t0
private theorem n7209_0_0j1 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7209_0_0v (by simp) n7209_0_0t1
private theorem n7209_0_0j2 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7209_0_0v (by simp) n7209_0_0t2
private theorem n7209_0_0j3 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7209_0_0v (by simp) n7209_0_0t3
private theorem n7209_0_0j5 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7209_0_0v (by simp) n7209_0_0t5
private theorem n7209_0_0j6 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7209_0_0v (fun _ => activeSpan131) n7209_0_0t6
private theorem n7209_0_0j7 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7209_0_0v (by simp) n7209_0_0t7
private theorem n7209_0_0j8 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7209_0_0v (by simp) n7209_0_0t8
private theorem n7209_0_0j9 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7209_0_0v (by simp) n7209_0_0t9
private theorem n7209_0_0j4 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7209_valid endpointValue7210_valid endpointPass7209_4
private theorem n7209_0_0j10 : SpanFeatureComponent (atomOwner ⟨7209,by decide⟩) 131 (⟨138136531,209715200,by decide,by decide⟩ : ℚ) (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7209_valid endpointValue7210_valid endpointPass7209_10
theorem atomReplay7209 : Numerics.SpanFeatureBounds (atomOwner ⟨7209,by decide⟩) (atomSpan ⟨7209,by decide⟩) (atomLeft ⟨7209,by decide⟩) (atomRight ⟨7209,by decide⟩) := by
  have hs : atomSpan ⟨7209,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7209,by decide⟩ = (⟨138136531,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7209,by decide⟩ = (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7209_0_0j0
  · exact n7209_0_0j1
  · exact n7209_0_0j2
  · exact n7209_0_0j3
  · exact n7209_0_0j4
  · exact n7209_0_0j5
  · exact n7209_0_0j6
  · exact n7209_0_0j7
  · exact n7209_0_0j8
  · exact n7209_0_0j9
  · exact n7209_0_0j10
private theorem n7210_0_0j0 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7210_0_0v (by simp) n7210_0_0t0
private theorem n7210_0_0j1 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7210_0_0v (by simp) n7210_0_0t1
private theorem n7210_0_0j2 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7210_0_0v (by simp) n7210_0_0t2
private theorem n7210_0_0j3 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7210_0_0v (by simp) n7210_0_0t3
private theorem n7210_0_0j5 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7210_0_0v (by simp) n7210_0_0t5
private theorem n7210_0_0j6 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7210_0_0v (fun _ => activeSpan131) n7210_0_0t6
private theorem n7210_0_0j7 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7210_0_0v (by simp) n7210_0_0t7
private theorem n7210_0_0j8 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7210_0_0v (by simp) n7210_0_0t8
private theorem n7210_0_0j9 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7210_0_0v (by simp) n7210_0_0t9
private theorem n7210_0_0j4 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7210_valid endpointValue7211_valid endpointPass7210_4
private theorem n7210_0_0j10 : SpanFeatureComponent (atomOwner ⟨7210,by decide⟩) 131 (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) (⟨3557,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7210_valid endpointValue7211_valid endpointPass7210_10
theorem atomReplay7210 : Numerics.SpanFeatureBounds (atomOwner ⟨7210,by decide⟩) (atomSpan ⟨7210,by decide⟩) (atomLeft ⟨7210,by decide⟩) (atomRight ⟨7210,by decide⟩) := by
  have hs : atomSpan ⟨7210,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7210,by decide⟩ = (⟨29837885057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7210,by decide⟩ = (⟨3557,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7210_0_0j0
  · exact n7210_0_0j1
  · exact n7210_0_0j2
  · exact n7210_0_0j3
  · exact n7210_0_0j4
  · exact n7210_0_0j5
  · exact n7210_0_0j6
  · exact n7210_0_0j7
  · exact n7210_0_0j8
  · exact n7210_0_0j9
  · exact n7210_0_0j10
private theorem n7211_0_0j0 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7211_0_0v (by simp) n7211_0_0t0
private theorem n7211_0_0j1 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7211_0_0v (by simp) n7211_0_0t1
private theorem n7211_0_0j2 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7211_0_0v (by simp) n7211_0_0t2
private theorem n7211_0_0j3 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7211_0_0v (by simp) n7211_0_0t3
private theorem n7211_0_0j5 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7211_0_0v (by simp) n7211_0_0t5
private theorem n7211_0_0j6 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7211_0_0v (fun _ => activeSpan131) n7211_0_0t6
private theorem n7211_0_0j7 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7211_0_0v (by simp) n7211_0_0t7
private theorem n7211_0_0j8 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7211_0_0v (by simp) n7211_0_0t8
private theorem n7211_0_0j9 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7211_0_0v (by simp) n7211_0_0t9
private theorem n7211_0_0j4 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7211_valid endpointValue7212_valid endpointPass7211_4
private theorem n7211_0_0j10 : SpanFeatureComponent (atomOwner ⟨7211,by decide⟩) 131 (⟨3557,5400,by decide,by decide⟩ : ℚ) (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7211_valid endpointValue7212_valid endpointPass7211_10
theorem atomReplay7211 : Numerics.SpanFeatureBounds (atomOwner ⟨7211,by decide⟩) (atomSpan ⟨7211,by decide⟩) (atomLeft ⟨7211,by decide⟩) (atomRight ⟨7211,by decide⟩) := by
  have hs : atomSpan ⟨7211,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7211,by decide⟩ = (⟨3557,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7211,by decide⟩ = (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7211_0_0j0
  · exact n7211_0_0j1
  · exact n7211_0_0j2
  · exact n7211_0_0j3
  · exact n7211_0_0j4
  · exact n7211_0_0j5
  · exact n7211_0_0j6
  · exact n7211_0_0j7
  · exact n7211_0_0j8
  · exact n7211_0_0j9
  · exact n7211_0_0j10
private theorem n7212_0_0j0 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7212_0_0v (by simp) n7212_0_0t0
private theorem n7212_0_0j1 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7212_0_0v (by simp) n7212_0_0t1
private theorem n7212_0_0j2 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7212_0_0v (by simp) n7212_0_0t2
private theorem n7212_0_0j3 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7212_0_0v (by simp) n7212_0_0t3
private theorem n7212_0_0j5 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7212_0_0v (by simp) n7212_0_0t5
private theorem n7212_0_0j6 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7212_0_0v (fun _ => activeSpan131) n7212_0_0t6
private theorem n7212_0_0j7 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7212_0_0v (by simp) n7212_0_0t7
private theorem n7212_0_0j8 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7212_0_0v (by simp) n7212_0_0t8
private theorem n7212_0_0j9 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7212_0_0v (by simp) n7212_0_0t9
private theorem n7212_0_0j4 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7212_valid endpointValue7213_valid endpointPass7212_4
private theorem n7212_0_0j10 : SpanFeatureComponent (atomOwner ⟨7212,by decide⟩) 131 (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7212_valid endpointValue7213_valid endpointPass7212_10
theorem atomReplay7212 : Numerics.SpanFeatureBounds (atomOwner ⟨7212,by decide⟩) (atomSpan ⟨7212,by decide⟩) (atomLeft ⟨7212,by decide⟩) (atomRight ⟨7212,by decide⟩) := by
  have hs : atomSpan ⟨7212,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7212,by decide⟩ = (⟨1105135981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7212,by decide⟩ = (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7212_0_0j0
  · exact n7212_0_0j1
  · exact n7212_0_0j2
  · exact n7212_0_0j3
  · exact n7212_0_0j4
  · exact n7212_0_0j5
  · exact n7212_0_0j6
  · exact n7212_0_0j7
  · exact n7212_0_0j8
  · exact n7212_0_0j9
  · exact n7212_0_0j10
private theorem n7213_0_0j0 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7213_0_0v (by simp) n7213_0_0t0
private theorem n7213_0_0j1 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7213_0_0v (by simp) n7213_0_0t1
private theorem n7213_0_0j2 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7213_0_0v (by simp) n7213_0_0t2
private theorem n7213_0_0j3 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7213_0_0v (by simp) n7213_0_0t3
private theorem n7213_0_0j5 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7213_0_0v (by simp) n7213_0_0t5
private theorem n7213_0_0j6 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7213_0_0v (fun _ => activeSpan131) n7213_0_0t6
private theorem n7213_0_0j7 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7213_0_0v (by simp) n7213_0_0t7
private theorem n7213_0_0j8 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7213_0_0v (by simp) n7213_0_0t8
private theorem n7213_0_0j9 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7213_0_0v (by simp) n7213_0_0t9
private theorem n7213_0_0j4 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7213_valid endpointValue7214_valid endpointPass7213_4
private theorem n7213_0_0j10 : SpanFeatureComponent (atomOwner ⟨7213,by decide⟩) 131 (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7213_valid endpointValue7214_valid endpointPass7213_10
theorem atomReplay7213 : Numerics.SpanFeatureBounds (atomOwner ⟨7213,by decide⟩) (atomSpan ⟨7213,by decide⟩) (atomLeft ⟨7213,by decide⟩) (atomRight ⟨7213,by decide⟩) := by
  have hs : atomSpan ⟨7213,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7213,by decide⟩ = (⟨3729882943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7213,by decide⟩ = (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7213_0_0j0
  · exact n7213_0_0j1
  · exact n7213_0_0j2
  · exact n7213_0_0j3
  · exact n7213_0_0j4
  · exact n7213_0_0j5
  · exact n7213_0_0j6
  · exact n7213_0_0j7
  · exact n7213_0_0j8
  · exact n7213_0_0j9
  · exact n7213_0_0j10
private theorem n7214_0_0j0 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7214_0_0v (by simp) n7214_0_0t0
private theorem n7214_0_0j1 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7214_0_0v (by simp) n7214_0_0t1
private theorem n7214_0_0j2 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7214_0_0v (by simp) n7214_0_0t2
private theorem n7214_0_0j3 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7214_0_0v (by simp) n7214_0_0t3
private theorem n7214_0_0j5 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7214_0_0v (by simp) n7214_0_0t5
private theorem n7214_0_0j6 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7214_0_0v (fun _ => activeSpan131) n7214_0_0t6
private theorem n7214_0_0j7 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7214_0_0v (by simp) n7214_0_0t7
private theorem n7214_0_0j8 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7214_0_0v (by simp) n7214_0_0t8
private theorem n7214_0_0j9 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7214_0_0v (by simp) n7214_0_0t9
private theorem n7214_0_0j4 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7214_valid endpointValue7215_valid endpointPass7214_4
private theorem n7214_0_0j10 : SpanFeatureComponent (atomOwner ⟨7214,by decide⟩) 131 (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) (⟨17268429,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7214_valid endpointValue7215_valid endpointPass7214_10
theorem atomReplay7214 : Numerics.SpanFeatureBounds (atomOwner ⟨7214,by decide⟩) (atomSpan ⟨7214,by decide⟩) (atomLeft ⟨7214,by decide⟩) (atomRight ⟨7214,by decide⟩) := by
  have hs : atomSpan ⟨7214,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7214,by decide⟩ = (⟨29839454821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7214,by decide⟩ = (⟨17268429,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7214_0_0j0
  · exact n7214_0_0j1
  · exact n7214_0_0j2
  · exact n7214_0_0j3
  · exact n7214_0_0j4
  · exact n7214_0_0j5
  · exact n7214_0_0j6
  · exact n7214_0_0j7
  · exact n7214_0_0j8
  · exact n7214_0_0j9
  · exact n7214_0_0j10
private theorem n7215_0_0j0 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7215_0_0v (by simp) n7215_0_0t0
private theorem n7215_0_0j1 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7215_0_0v (by simp) n7215_0_0t1
private theorem n7215_0_0j2 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7215_0_0v (by simp) n7215_0_0t2
private theorem n7215_0_0j3 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7215_0_0v (by simp) n7215_0_0t3
private theorem n7215_0_0j5 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7215_0_0v (by simp) n7215_0_0t5
private theorem n7215_0_0j6 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7215_0_0v (fun _ => activeSpan131) n7215_0_0t6
private theorem n7215_0_0j7 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7215_0_0v (by simp) n7215_0_0t7
private theorem n7215_0_0j8 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7215_0_0v (by simp) n7215_0_0t8
private theorem n7215_0_0j9 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7215_0_0v (by simp) n7215_0_0t9
private theorem n7215_0_0j4 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7215_valid endpointValue7216_valid endpointPass7215_4
private theorem n7215_0_0j10 : SpanFeatureComponent (atomOwner ⟨7215,by decide⟩) 131 (⟨17268429,26214400,by decide,by decide⟩ : ℚ) (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7215_valid endpointValue7216_valid endpointPass7215_10
theorem atomReplay7215 : Numerics.SpanFeatureBounds (atomOwner ⟨7215,by decide⟩) (atomSpan ⟨7215,by decide⟩) (atomLeft ⟨7215,by decide⟩) (atomRight ⟨7215,by decide⟩) := by
  have hs : atomSpan ⟨7215,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7215,by decide⟩ = (⟨17268429,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7215,by decide⟩ = (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7215_0_0j0
  · exact n7215_0_0j1
  · exact n7215_0_0j2
  · exact n7215_0_0j3
  · exact n7215_0_0j4
  · exact n7215_0_0j5
  · exact n7215_0_0j6
  · exact n7215_0_0j7
  · exact n7215_0_0j8
  · exact n7215_0_0j9
  · exact n7215_0_0j10
private theorem n7216_0_0j0 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7216_0_0v (by simp) n7216_0_0t0
private theorem n7216_0_0j1 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7216_0_0v (by simp) n7216_0_0t1
private theorem n7216_0_0j2 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7216_0_0v (by simp) n7216_0_0t2
private theorem n7216_0_0j3 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7216_0_0v (by simp) n7216_0_0t3
private theorem n7216_0_0j5 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7216_0_0v (by simp) n7216_0_0t5
private theorem n7216_0_0j6 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7216_0_0v (fun _ => activeSpan131) n7216_0_0t6
private theorem n7216_0_0j7 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7216_0_0v (by simp) n7216_0_0t7
private theorem n7216_0_0j8 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7216_0_0v (by simp) n7216_0_0t8
private theorem n7216_0_0j9 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7216_0_0v (by simp) n7216_0_0t9
private theorem n7216_0_0j4 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7216_valid endpointValue7217_valid endpointPass7216_4
private theorem n7216_0_0j10 : SpanFeatureComponent (atomOwner ⟨7216,by decide⟩) 131 (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7216_valid endpointValue7217_valid endpointPass7216_10
theorem atomReplay7216 : Numerics.SpanFeatureBounds (atomOwner ⟨7216,by decide⟩) (atomSpan ⟨7216,by decide⟩) (atomLeft ⟨7216,by decide⟩) (atomRight ⟨7216,by decide⟩) := by
  have hs : atomSpan ⟨7216,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7216,by decide⟩ = (⟨29840235011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7216,by decide⟩ = (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7216_0_0j0
  · exact n7216_0_0j1
  · exact n7216_0_0j2
  · exact n7216_0_0j3
  · exact n7216_0_0j4
  · exact n7216_0_0j5
  · exact n7216_0_0j6
  · exact n7216_0_0j7
  · exact n7216_0_0j8
  · exact n7216_0_0j9
  · exact n7216_0_0j10
private theorem n7217_0_0j0 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7217_0_0v (by simp) n7217_0_0t0
private theorem n7217_0_0j1 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7217_0_0v (by simp) n7217_0_0t1
private theorem n7217_0_0j2 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7217_0_0v (by simp) n7217_0_0t2
private theorem n7217_0_0j3 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7217_0_0v (by simp) n7217_0_0t3
private theorem n7217_0_0j5 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7217_0_0v (by simp) n7217_0_0t5
private theorem n7217_0_0j6 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7217_0_0v (fun _ => activeSpan131) n7217_0_0t6
private theorem n7217_0_0j7 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7217_0_0v (by simp) n7217_0_0t7
private theorem n7217_0_0j8 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7217_0_0v (by simp) n7217_0_0t8
private theorem n7217_0_0j9 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7217_0_0v (by simp) n7217_0_0t9
private theorem n7217_0_0j4 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7217_valid endpointValue7218_valid endpointPass7217_4
private theorem n7217_0_0j10 : SpanFeatureComponent (atomOwner ⟨7217,by decide⟩) 131 (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7217_valid endpointValue7218_valid endpointPass7217_10
theorem atomReplay7217 : Numerics.SpanFeatureBounds (atomOwner ⟨7217,by decide⟩) (atomSpan ⟨7217,by decide⟩) (atomLeft ⟨7217,by decide⟩) (atomRight ⟨7217,by decide⟩) := by
  have hs : atomSpan ⟨7217,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7217,by decide⟩ = (⟨3730077989,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7217,by decide⟩ = (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7217_0_0j0
  · exact n7217_0_0j1
  · exact n7217_0_0j2
  · exact n7217_0_0j3
  · exact n7217_0_0j4
  · exact n7217_0_0j5
  · exact n7217_0_0j6
  · exact n7217_0_0j7
  · exact n7217_0_0j8
  · exact n7217_0_0j9
  · exact n7217_0_0j10
private theorem n7218_0_0j0 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7218_0_0v (by simp) n7218_0_0t0
private theorem n7218_0_0j1 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7218_0_0v (by simp) n7218_0_0t1
private theorem n7218_0_0j2 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7218_0_0v (by simp) n7218_0_0t2
private theorem n7218_0_0j3 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7218_0_0v (by simp) n7218_0_0t3
private theorem n7218_0_0j5 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7218_0_0v (by simp) n7218_0_0t5
private theorem n7218_0_0j6 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7218_0_0v (fun _ => activeSpan131) n7218_0_0t6
private theorem n7218_0_0j7 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7218_0_0v (by simp) n7218_0_0t7
private theorem n7218_0_0j8 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7218_0_0v (by simp) n7218_0_0t8
private theorem n7218_0_0j9 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7218_0_0v (by simp) n7218_0_0t9
private theorem n7218_0_0j4 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7218_valid endpointValue7219_valid endpointPass7218_4
private theorem n7218_0_0j10 : SpanFeatureComponent (atomOwner ⟨7218,by decide⟩) 131 (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) (⟨58283983,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7218_valid endpointValue7219_valid endpointPass7218_10
theorem atomReplay7218 : Numerics.SpanFeatureBounds (atomOwner ⟨7218,by decide⟩) (atomSpan ⟨7218,by decide⟩) (atomLeft ⟨7218,by decide⟩) (atomRight ⟨7218,by decide⟩) := by
  have hs : atomSpan ⟨7218,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7218,by decide⟩ = (⟨1105222667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7218,by decide⟩ = (⟨58283983,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7218_0_0j0
  · exact n7218_0_0j1
  · exact n7218_0_0j2
  · exact n7218_0_0j3
  · exact n7218_0_0j4
  · exact n7218_0_0j5
  · exact n7218_0_0j6
  · exact n7218_0_0j7
  · exact n7218_0_0j8
  · exact n7218_0_0j9
  · exact n7218_0_0j10
private theorem n7219_0_0j0 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7219_0_0v (by simp) n7219_0_0t0
private theorem n7219_0_0j1 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7219_0_0v (by simp) n7219_0_0t1
private theorem n7219_0_0j2 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7219_0_0v (by simp) n7219_0_0t2
private theorem n7219_0_0j3 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7219_0_0v (by simp) n7219_0_0t3
private theorem n7219_0_0j5 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7219_0_0v (by simp) n7219_0_0t5
private theorem n7219_0_0j6 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7219_0_0v (fun _ => activeSpan131) n7219_0_0t6
private theorem n7219_0_0j7 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7219_0_0v (by simp) n7219_0_0t7
private theorem n7219_0_0j8 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7219_0_0v (by simp) n7219_0_0t8
private theorem n7219_0_0j9 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7219_0_0v (by simp) n7219_0_0t9
private theorem n7219_0_0j4 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7219_valid endpointValue7220_valid endpointPass7219_4
private theorem n7219_0_0j10 : SpanFeatureComponent (atomOwner ⟨7219,by decide⟩) 131 (⟨58283983,88473600,by decide,by decide⟩ : ℚ) (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7219_valid endpointValue7220_valid endpointPass7219_10
theorem atomReplay7219 : Numerics.SpanFeatureBounds (atomOwner ⟨7219,by decide⟩) (atomSpan ⟨7219,by decide⟩) (atomLeft ⟨7219,by decide⟩) (atomRight ⟨7219,by decide⟩) := by
  have hs : atomSpan ⟨7219,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7219,by decide⟩ = (⟨58283983,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7219,by decide⟩ = (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7219_0_0j0
  · exact n7219_0_0j1
  · exact n7219_0_0j2
  · exact n7219_0_0j3
  · exact n7219_0_0j4
  · exact n7219_0_0j5
  · exact n7219_0_0j6
  · exact n7219_0_0j7
  · exact n7219_0_0j8
  · exact n7219_0_0j9
  · exact n7219_0_0j10
private theorem n7220_0_0j0 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7220_0_0v (by simp) n7220_0_0t0
private theorem n7220_0_0j1 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7220_0_0v (by simp) n7220_0_0t1
private theorem n7220_0_0j2 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7220_0_0v (by simp) n7220_0_0t2
private theorem n7220_0_0j3 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7220_0_0v (by simp) n7220_0_0t3
private theorem n7220_0_0j5 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7220_0_0v (by simp) n7220_0_0t5
private theorem n7220_0_0j6 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7220_0_0v (fun _ => activeSpan131) n7220_0_0t6
private theorem n7220_0_0j7 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7220_0_0v (by simp) n7220_0_0t7
private theorem n7220_0_0j8 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7220_0_0v (by simp) n7220_0_0t8
private theorem n7220_0_0j9 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7220_0_0v (by simp) n7220_0_0t9
private theorem n7220_0_0j4 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7220_valid endpointValue7221_valid endpointPass7220_4
private theorem n7220_0_0j10 : SpanFeatureComponent (atomOwner ⟨7220,by decide⟩) 131 (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) (⟨138158201,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7220_valid endpointValue7221_valid endpointPass7220_10
theorem atomReplay7220 : Numerics.SpanFeatureBounds (atomOwner ⟨7220,by decide⟩) (atomSpan ⟨7220,by decide⟩) (atomLeft ⟨7220,by decide⟩) (atomRight ⟨7220,by decide⟩) := by
  have hs : atomSpan ⟨7220,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7220,by decide⟩ = (⟨29841785767,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7220,by decide⟩ = (⟨138158201,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7220_0_0j0
  · exact n7220_0_0j1
  · exact n7220_0_0j2
  · exact n7220_0_0j3
  · exact n7220_0_0j4
  · exact n7220_0_0j5
  · exact n7220_0_0j6
  · exact n7220_0_0j7
  · exact n7220_0_0j8
  · exact n7220_0_0j9
  · exact n7220_0_0j10
private theorem n7221_0_0j0 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7221_0_0v (by simp) n7221_0_0t0
private theorem n7221_0_0j1 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7221_0_0v (by simp) n7221_0_0t1
private theorem n7221_0_0j2 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7221_0_0v (by simp) n7221_0_0t2
private theorem n7221_0_0j3 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7221_0_0v (by simp) n7221_0_0t3
private theorem n7221_0_0j5 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7221_0_0v (by simp) n7221_0_0t5
private theorem n7221_0_0j6 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7221_0_0v (fun _ => activeSpan131) n7221_0_0t6
private theorem n7221_0_0j7 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7221_0_0v (by simp) n7221_0_0t7
private theorem n7221_0_0j8 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7221_0_0v (by simp) n7221_0_0t8
private theorem n7221_0_0j9 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7221_0_0v (by simp) n7221_0_0t9
private theorem n7221_0_0j4 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7221_valid endpointValue7222_valid endpointPass7221_4
private theorem n7221_0_0j10 : SpanFeatureComponent (atomOwner ⟨7221,by decide⟩) 131 (⟨138158201,209715200,by decide,by decide⟩ : ℚ) (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7221_valid endpointValue7222_valid endpointPass7221_10
theorem atomReplay7221 : Numerics.SpanFeatureBounds (atomOwner ⟨7221,by decide⟩) (atomSpan ⟨7221,by decide⟩) (atomLeft ⟨7221,by decide⟩) (atomRight ⟨7221,by decide⟩) := by
  have hs : atomSpan ⟨7221,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7221,by decide⟩ = (⟨138158201,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7221,by decide⟩ = (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7221_0_0j0
  · exact n7221_0_0j1
  · exact n7221_0_0j2
  · exact n7221_0_0j3
  · exact n7221_0_0j4
  · exact n7221_0_0j5
  · exact n7221_0_0j6
  · exact n7221_0_0j7
  · exact n7221_0_0j8
  · exact n7221_0_0j9
  · exact n7221_0_0j10
private theorem n7222_0_0j0 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7222_0_0v (by simp) n7222_0_0t0
private theorem n7222_0_0j1 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7222_0_0v (by simp) n7222_0_0t1
private theorem n7222_0_0j2 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7222_0_0v (by simp) n7222_0_0t2
private theorem n7222_0_0j3 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7222_0_0v (by simp) n7222_0_0t3
private theorem n7222_0_0j5 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7222_0_0v (by simp) n7222_0_0t5
private theorem n7222_0_0j6 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7222_0_0v (fun _ => activeSpan131) n7222_0_0t6
private theorem n7222_0_0j7 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7222_0_0v (by simp) n7222_0_0t7
private theorem n7222_0_0j8 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7222_0_0v (by simp) n7222_0_0t8
private theorem n7222_0_0j9 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7222_0_0v (by simp) n7222_0_0t9
private theorem n7222_0_0j4 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7222_valid endpointValue7223_valid endpointPass7222_4
private theorem n7222_0_0j10 : SpanFeatureComponent (atomOwner ⟨7222,by decide⟩) 131 (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) (⟨466295941,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7222_valid endpointValue7223_valid endpointPass7222_10
theorem atomReplay7222 : Numerics.SpanFeatureBounds (atomOwner ⟨7222,by decide⟩) (atomSpan ⟨7222,by decide⟩) (atomLeft ⟨7222,by decide⟩) (atomRight ⟨7222,by decide⟩) := by
  have hs : atomSpan ⟨7222,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7222,by decide⟩ = (⟨29842556237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7222,by decide⟩ = (⟨466295941,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7222_0_0j0
  · exact n7222_0_0j1
  · exact n7222_0_0j2
  · exact n7222_0_0j3
  · exact n7222_0_0j4
  · exact n7222_0_0j5
  · exact n7222_0_0j6
  · exact n7222_0_0j7
  · exact n7222_0_0j8
  · exact n7222_0_0j9
  · exact n7222_0_0j10
private theorem n7223_0_0j0 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7223_0_0v (by simp) n7223_0_0t0
private theorem n7223_0_0j1 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7223_0_0v (by simp) n7223_0_0t1
private theorem n7223_0_0j2 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7223_0_0v (by simp) n7223_0_0t2
private theorem n7223_0_0j3 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7223_0_0v (by simp) n7223_0_0t3
private theorem n7223_0_0j5 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7223_0_0v (by simp) n7223_0_0t5
private theorem n7223_0_0j6 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7223_0_0v (fun _ => activeSpan131) n7223_0_0t6
private theorem n7223_0_0j7 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7223_0_0v (by simp) n7223_0_0t7
private theorem n7223_0_0j8 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7223_0_0v (by simp) n7223_0_0t8
private theorem n7223_0_0j9 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7223_0_0v (by simp) n7223_0_0t9
private theorem n7223_0_0j4 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7223_valid endpointValue7224_valid endpointPass7223_4
private theorem n7223_0_0j10 : SpanFeatureComponent (atomOwner ⟨7223,by decide⟩) 131 (⟨466295941,707788800,by decide,by decide⟩ : ℚ) (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7223_valid endpointValue7224_valid endpointPass7223_10
theorem atomReplay7223 : Numerics.SpanFeatureBounds (atomOwner ⟨7223,by decide⟩) (atomSpan ⟨7223,by decide⟩) (atomLeft ⟨7223,by decide⟩) (atomRight ⟨7223,by decide⟩) := by
  have hs : atomSpan ⟨7223,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7223,by decide⟩ = (⟨466295941,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7223,by decide⟩ = (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7223_0_0j0
  · exact n7223_0_0j1
  · exact n7223_0_0j2
  · exact n7223_0_0j3
  · exact n7223_0_0j4
  · exact n7223_0_0j5
  · exact n7223_0_0j6
  · exact n7223_0_0j7
  · exact n7223_0_0j8
  · exact n7223_0_0j9
  · exact n7223_0_0j10
private theorem n7224_0_0j0 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7224_0_0v (by simp) n7224_0_0t0
private theorem n7224_0_0j1 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7224_0_0v (by simp) n7224_0_0t1
private theorem n7224_0_0j2 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7224_0_0v (by simp) n7224_0_0t2
private theorem n7224_0_0j3 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7224_0_0v (by simp) n7224_0_0t3
private theorem n7224_0_0j5 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7224_0_0v (by simp) n7224_0_0t5
private theorem n7224_0_0j6 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7224_0_0v (fun _ => activeSpan131) n7224_0_0t6
private theorem n7224_0_0j7 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7224_0_0v (by simp) n7224_0_0t7
private theorem n7224_0_0j8 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7224_0_0v (by simp) n7224_0_0t8
private theorem n7224_0_0j9 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7224_0_0v (by simp) n7224_0_0t9
private theorem n7224_0_0j4 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7224_valid endpointValue7225_valid endpointPass7224_4
private theorem n7224_0_0j10 : SpanFeatureComponent (atomOwner ⟨7224,by decide⟩) 131 (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7224_valid endpointValue7225_valid endpointPass7224_10
theorem atomReplay7224 : Numerics.SpanFeatureBounds (atomOwner ⟨7224,by decide⟩) (atomSpan ⟨7224,by decide⟩) (atomLeft ⟨7224,by decide⟩) (atomRight ⟨7224,by decide⟩) := by
  have hs : atomSpan ⟨7224,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7224,by decide⟩ = (⟨1105308273,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7224,by decide⟩ = (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7224_0_0j0
  · exact n7224_0_0j1
  · exact n7224_0_0j2
  · exact n7224_0_0j3
  · exact n7224_0_0j4
  · exact n7224_0_0j5
  · exact n7224_0_0j6
  · exact n7224_0_0j7
  · exact n7224_0_0j8
  · exact n7224_0_0j9
  · exact n7224_0_0j10
private theorem n7225_0_0j0 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7225_0_0v (by simp) n7225_0_0t0
private theorem n7225_0_0j1 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7225_0_0v (by simp) n7225_0_0t1
private theorem n7225_0_0j2 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7225_0_0v (by simp) n7225_0_0t2
private theorem n7225_0_0j3 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7225_0_0v (by simp) n7225_0_0t3
private theorem n7225_0_0j5 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7225_0_0v (by simp) n7225_0_0t5
private theorem n7225_0_0j6 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7225_0_0v (fun _ => activeSpan131) n7225_0_0t6
private theorem n7225_0_0j7 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7225_0_0v (by simp) n7225_0_0t7
private theorem n7225_0_0j8 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7225_0_0v (by simp) n7225_0_0t8
private theorem n7225_0_0j9 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7225_0_0v (by simp) n7225_0_0t9
private theorem n7225_0_0j4 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7225_valid endpointValue7226_valid endpointPass7225_4
private theorem n7225_0_0j10 : SpanFeatureComponent (atomOwner ⟨7225,by decide⟩) 131 (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7225_valid endpointValue7226_valid endpointPass7225_10
theorem atomReplay7225 : Numerics.SpanFeatureBounds (atomOwner ⟨7225,by decide⟩) (atomSpan ⟨7225,by decide⟩) (atomLeft ⟨7225,by decide⟩) (atomRight ⟨7225,by decide⟩) := by
  have hs : atomSpan ⟨7225,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7225,by decide⟩ = (⟨3730463209,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7225,by decide⟩ = (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7225_0_0j0
  · exact n7225_0_0j1
  · exact n7225_0_0j2
  · exact n7225_0_0j3
  · exact n7225_0_0j4
  · exact n7225_0_0j5
  · exact n7225_0_0j6
  · exact n7225_0_0j7
  · exact n7225_0_0j8
  · exact n7225_0_0j9
  · exact n7225_0_0j10
private theorem n7226_0_0j0 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7226_0_0v (by simp) n7226_0_0t0
private theorem n7226_0_0j1 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7226_0_0v (by simp) n7226_0_0t1
private theorem n7226_0_0j2 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7226_0_0v (by simp) n7226_0_0t2
private theorem n7226_0_0j3 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7226_0_0v (by simp) n7226_0_0t3
private theorem n7226_0_0j5 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7226_0_0v (by simp) n7226_0_0t5
private theorem n7226_0_0j6 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7226_0_0v (fun _ => activeSpan131) n7226_0_0t6
private theorem n7226_0_0j7 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7226_0_0v (by simp) n7226_0_0t7
private theorem n7226_0_0j8 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7226_0_0v (by simp) n7226_0_0t8
private theorem n7226_0_0j9 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7226_0_0v (by simp) n7226_0_0t9
private theorem n7226_0_0j4 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7226_valid endpointValue7227_valid endpointPass7226_4
private theorem n7226_0_0j10 : SpanFeatureComponent (atomOwner ⟨7226,by decide⟩) 131 (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) (⟨269861,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7226_valid endpointValue7227_valid endpointPass7226_10
theorem atomReplay7226 : Numerics.SpanFeatureBounds (atomOwner ⟨7226,by decide⟩) (atomSpan ⟨7226,by decide⟩) (atomLeft ⟨7226,by decide⟩) (atomRight ⟨7226,by decide⟩) := by
  have hs : atomSpan ⟨7226,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7226,by decide⟩ = (⟨29844087121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7226,by decide⟩ = (⟨269861,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7226_0_0j0
  · exact n7226_0_0j1
  · exact n7226_0_0j2
  · exact n7226_0_0j3
  · exact n7226_0_0j4
  · exact n7226_0_0j5
  · exact n7226_0_0j6
  · exact n7226_0_0j7
  · exact n7226_0_0j8
  · exact n7226_0_0j9
  · exact n7226_0_0j10
private theorem n7227_0_0j0 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7227_0_0v (by simp) n7227_0_0t0
private theorem n7227_0_0j1 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7227_0_0v (by simp) n7227_0_0t1
private theorem n7227_0_0j2 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7227_0_0v (by simp) n7227_0_0t2
private theorem n7227_0_0j3 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7227_0_0v (by simp) n7227_0_0t3
private theorem n7227_0_0j5 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7227_0_0v (by simp) n7227_0_0t5
private theorem n7227_0_0j6 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7227_0_0v (fun _ => activeSpan131) n7227_0_0t6
private theorem n7227_0_0j7 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7227_0_0v (by simp) n7227_0_0t7
private theorem n7227_0_0j8 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7227_0_0v (by simp) n7227_0_0t8
private theorem n7227_0_0j9 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7227_0_0v (by simp) n7227_0_0t9
private theorem n7227_0_0j4 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7227_valid endpointValue7228_valid endpointPass7227_4
private theorem n7227_0_0j10 : SpanFeatureComponent (atomOwner ⟨7227,by decide⟩) 131 (⟨269861,409600,by decide,by decide⟩ : ℚ) (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7227_valid endpointValue7228_valid endpointPass7227_10
theorem atomReplay7227 : Numerics.SpanFeatureBounds (atomOwner ⟨7227,by decide⟩) (atomSpan ⟨7227,by decide⟩) (atomLeft ⟨7227,by decide⟩) (atomRight ⟨7227,by decide⟩) := by
  have hs : atomSpan ⟨7227,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7227,by decide⟩ = (⟨269861,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7227,by decide⟩ = (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7227_0_0j0
  · exact n7227_0_0j1
  · exact n7227_0_0j2
  · exact n7227_0_0j3
  · exact n7227_0_0j4
  · exact n7227_0_0j5
  · exact n7227_0_0j6
  · exact n7227_0_0j7
  · exact n7227_0_0j8
  · exact n7227_0_0j9
  · exact n7227_0_0j10
private theorem n7228_0_0j0 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7228_0_0v (by simp) n7228_0_0t0
private theorem n7228_0_0j1 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7228_0_0v (by simp) n7228_0_0t1
private theorem n7228_0_0j2 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7228_0_0v (by simp) n7228_0_0t2
private theorem n7228_0_0j3 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7228_0_0v (by simp) n7228_0_0t3
private theorem n7228_0_0j5 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7228_0_0v (by simp) n7228_0_0t5
private theorem n7228_0_0j6 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7228_0_0v (fun _ => activeSpan131) n7228_0_0t6
private theorem n7228_0_0j7 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7228_0_0v (by simp) n7228_0_0t7
private theorem n7228_0_0j8 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7228_0_0v (by simp) n7228_0_0t8
private theorem n7228_0_0j9 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7228_0_0v (by simp) n7228_0_0t9
private theorem n7228_0_0j4 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7228_valid endpointValue7229_valid endpointPass7228_4
private theorem n7228_0_0j10 : SpanFeatureComponent (atomOwner ⟨7228,by decide⟩) 131 (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7228_valid endpointValue7229_valid endpointPass7228_10
theorem atomReplay7228 : Numerics.SpanFeatureBounds (atomOwner ⟨7228,by decide⟩) (atomSpan ⟨7228,by decide⟩) (atomLeft ⟨7228,by decide⟩) (atomRight ⟨7228,by decide⟩) := by
  have hs : atomSpan ⟨7228,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7228,by decide⟩ = (⟨29844847439,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7228,by decide⟩ = (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7228_0_0j0
  · exact n7228_0_0j1
  · exact n7228_0_0j2
  · exact n7228_0_0j3
  · exact n7228_0_0j4
  · exact n7228_0_0j5
  · exact n7228_0_0j6
  · exact n7228_0_0j7
  · exact n7228_0_0j8
  · exact n7228_0_0j9
  · exact n7228_0_0j10
private theorem n7229_0_0j0 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7229_0_0v (by simp) n7229_0_0t0
private theorem n7229_0_0j1 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7229_0_0v (by simp) n7229_0_0t1
private theorem n7229_0_0j2 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7229_0_0v (by simp) n7229_0_0t2
private theorem n7229_0_0j3 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7229_0_0v (by simp) n7229_0_0t3
private theorem n7229_0_0j5 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7229_0_0v (by simp) n7229_0_0t5
private theorem n7229_0_0j6 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7229_0_0v (fun _ => activeSpan131) n7229_0_0t6
private theorem n7229_0_0j7 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7229_0_0v (by simp) n7229_0_0t7
private theorem n7229_0_0j8 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7229_0_0v (by simp) n7229_0_0t8
private theorem n7229_0_0j9 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7229_0_0v (by simp) n7229_0_0t9
private theorem n7229_0_0j4 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7229_valid endpointValue7230_valid endpointPass7229_4
private theorem n7229_0_0j10 : SpanFeatureComponent (atomOwner ⟨7229,by decide⟩) 131 (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7229_valid endpointValue7230_valid endpointPass7229_10
theorem atomReplay7229 : Numerics.SpanFeatureBounds (atomOwner ⟨7229,by decide⟩) (atomSpan ⟨7229,by decide⟩) (atomLeft ⟨7229,by decide⟩) (atomRight ⟨7229,by decide⟩) := by
  have hs : atomSpan ⟨7229,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7229,by decide⟩ = (⟨3730653287,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7229,by decide⟩ = (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7229_0_0j0
  · exact n7229_0_0j1
  · exact n7229_0_0j2
  · exact n7229_0_0j3
  · exact n7229_0_0j4
  · exact n7229_0_0j5
  · exact n7229_0_0j6
  · exact n7229_0_0j7
  · exact n7229_0_0j8
  · exact n7229_0_0j9
  · exact n7229_0_0j10
private theorem n7230_0_0j0 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7230_0_0v (by simp) n7230_0_0t0
private theorem n7230_0_0j1 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7230_0_0v (by simp) n7230_0_0t1
private theorem n7230_0_0j2 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7230_0_0v (by simp) n7230_0_0t2
private theorem n7230_0_0j3 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7230_0_0v (by simp) n7230_0_0t3
private theorem n7230_0_0j5 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7230_0_0v (by simp) n7230_0_0t5
private theorem n7230_0_0j6 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7230_0_0v (fun _ => activeSpan131) n7230_0_0t6
private theorem n7230_0_0j7 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7230_0_0v (by simp) n7230_0_0t7
private theorem n7230_0_0j8 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7230_0_0v (by simp) n7230_0_0t8
private theorem n7230_0_0j9 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7230_0_0v (by simp) n7230_0_0t9
private theorem n7230_0_0j4 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7230_valid endpointValue7231_valid endpointPass7230_4
private theorem n7230_0_0j10 : SpanFeatureComponent (atomOwner ⟨7230,by decide⟩) 131 (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) (⟨466343459,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7230_valid endpointValue7231_valid endpointPass7230_10
theorem atomReplay7230 : Numerics.SpanFeatureBounds (atomOwner ⟨7230,by decide⟩) (atomSpan ⟨7230,by decide⟩) (atomLeft ⟨7230,by decide⟩) (atomRight ⟨7230,by decide⟩) := by
  have hs : atomSpan ⟨7230,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7230,by decide⟩ = (⟨1105392751,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7230,by decide⟩ = (⟨466343459,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7230_0_0j0
  · exact n7230_0_0j1
  · exact n7230_0_0j2
  · exact n7230_0_0j3
  · exact n7230_0_0j4
  · exact n7230_0_0j5
  · exact n7230_0_0j6
  · exact n7230_0_0j7
  · exact n7230_0_0j8
  · exact n7230_0_0j9
  · exact n7230_0_0j10
private theorem n7231_0_0j0 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7231_0_0v (by simp) n7231_0_0t0
private theorem n7231_0_0j1 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7231_0_0v (by simp) n7231_0_0t1
private theorem n7231_0_0j2 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7231_0_0v (by simp) n7231_0_0t2
private theorem n7231_0_0j3 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7231_0_0v (by simp) n7231_0_0t3
private theorem n7231_0_0j5 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7231_0_0v (by simp) n7231_0_0t5
private theorem n7231_0_0j6 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7231_0_0v (fun _ => activeSpan131) n7231_0_0t6
private theorem n7231_0_0j7 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7231_0_0v (by simp) n7231_0_0t7
private theorem n7231_0_0j8 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7231_0_0v (by simp) n7231_0_0t8
private theorem n7231_0_0j9 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7231_0_0v (by simp) n7231_0_0t9
private theorem n7231_0_0j4 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7231_valid endpointValue7232_valid endpointPass7231_4
private theorem n7231_0_0j10 : SpanFeatureComponent (atomOwner ⟨7231,by decide⟩) 131 (⟨466343459,707788800,by decide,by decide⟩ : ℚ) (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7231_valid endpointValue7232_valid endpointPass7231_10
theorem atomReplay7231 : Numerics.SpanFeatureBounds (atomOwner ⟨7231,by decide⟩) (atomSpan ⟨7231,by decide⟩) (atomLeft ⟨7231,by decide⟩) (atomRight ⟨7231,by decide⟩) := by
  have hs : atomSpan ⟨7231,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7231,by decide⟩ = (⟨466343459,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7231,by decide⟩ = (⟨29846357587,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7231_0_0j0
  · exact n7231_0_0j1
  · exact n7231_0_0j2
  · exact n7231_0_0j3
  · exact n7231_0_0j4
  · exact n7231_0_0j5
  · exact n7231_0_0j6
  · exact n7231_0_0j7
  · exact n7231_0_0j8
  · exact n7231_0_0j9
  · exact n7231_0_0j10

theorem replayPart225 : CoversIndices AtomReplayed 7200 7232 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7200 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7200
  · intro h
    exact atomReplay7201
  · intro h
    exact atomReplay7202
  · intro h
    exact atomReplay7203
  · intro h
    exact atomReplay7204
  · intro h
    exact atomReplay7205
  · intro h
    exact atomReplay7206
  · intro h
    exact atomReplay7207
  · intro h
    exact atomReplay7208
  · intro h
    exact atomReplay7209
  · intro h
    exact atomReplay7210
  · intro h
    exact atomReplay7211
  · intro h
    exact atomReplay7212
  · intro h
    exact atomReplay7213
  · intro h
    exact atomReplay7214
  · intro h
    exact atomReplay7215
  · intro h
    exact atomReplay7216
  · intro h
    exact atomReplay7217
  · intro h
    exact atomReplay7218
  · intro h
    exact atomReplay7219
  · intro h
    exact atomReplay7220
  · intro h
    exact atomReplay7221
  · intro h
    exact atomReplay7222
  · intro h
    exact atomReplay7223
  · intro h
    exact atomReplay7224
  · intro h
    exact atomReplay7225
  · intro h
    exact atomReplay7226
  · intro h
    exact atomReplay7227
  · intro h
    exact atomReplay7228
  · intro h
    exact atomReplay7229
  · intro h
    exact atomReplay7230
  · intro h
    exact atomReplay7231
end Frankl.CertificateFeature
