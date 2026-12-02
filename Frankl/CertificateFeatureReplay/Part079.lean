import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part079
import Frankl.CertificateFeatureReplay.Part077
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2528_0_0j0 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2528_0_0v (by simp) n2528_0_0t0
private theorem n2528_0_0j1 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2528_0_0v (by simp) n2528_0_0t1
private theorem n2528_0_0j2 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2528_0_0v (by simp) n2528_0_0t2
private theorem n2528_0_0j3 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2528_0_0v (by simp) n2528_0_0t3
private theorem n2528_0_0j5 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2528_0_0v (by simp) n2528_0_0t5
private theorem n2528_0_0j6 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2528_0_0v (fun _ => activeSpan124) n2528_0_0t6
private theorem n2528_0_0j7 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2528_0_0v (by simp) n2528_0_0t7
private theorem n2528_0_0j8 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2528_0_0v (by simp) n2528_0_0t8
private theorem n2528_0_0j9 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2528_0_0v (by simp) n2528_0_0t9
private theorem n2528_0_0j4 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2528_valid endpointValue2529_valid endpointPass2528_4
private theorem n2528_0_0j10 : SpanFeatureComponent (atomOwner ⟨2528,by decide⟩) 124 (⟨26055451,41943040,by decide,by decide⟩ : ℚ) (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2528_valid endpointValue2529_valid endpointPass2528_10
theorem atomReplay2528 : Numerics.SpanFeatureBounds (atomOwner ⟨2528,by decide⟩) (atomSpan ⟨2528,by decide⟩) (atomLeft ⟨2528,by decide⟩) (atomRight ⟨2528,by decide⟩) := by
  have hs : atomSpan ⟨2528,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2528,by decide⟩ = (⟨26055451,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2528,by decide⟩ = (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2528_0_0j0
  · exact n2528_0_0j1
  · exact n2528_0_0j2
  · exact n2528_0_0j3
  · exact n2528_0_0j4
  · exact n2528_0_0j5
  · exact n2528_0_0j6
  · exact n2528_0_0j7
  · exact n2528_0_0j8
  · exact n2528_0_0j9
  · exact n2528_0_0j10
private theorem n2529_0_0j0 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2529_0_0v (by simp) n2529_0_0t0
private theorem n2529_0_0j1 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2529_0_0v (by simp) n2529_0_0t1
private theorem n2529_0_0j2 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2529_0_0v (by simp) n2529_0_0t2
private theorem n2529_0_0j3 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2529_0_0v (by simp) n2529_0_0t3
private theorem n2529_0_0j5 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2529_0_0v (by simp) n2529_0_0t5
private theorem n2529_0_0j6 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2529_0_0v (fun _ => activeSpan124) n2529_0_0t6
private theorem n2529_0_0j7 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2529_0_0v (by simp) n2529_0_0t7
private theorem n2529_0_0j8 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2529_0_0v (by simp) n2529_0_0t8
private theorem n2529_0_0j9 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2529_0_0v (by simp) n2529_0_0t9
private theorem n2529_0_0j4 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2529_valid endpointValue2530_valid endpointPass2529_4
private theorem n2529_0_0j10 : SpanFeatureComponent (atomOwner ⟨2529,by decide⟩) 124 (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) (⟨2198489,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2529_valid endpointValue2530_valid endpointPass2529_10
theorem atomReplay2529 : Numerics.SpanFeatureBounds (atomOwner ⟨2529,by decide⟩) (atomSpan ⟨2529,by decide⟩) (atomLeft ⟨2529,by decide⟩) (atomRight ⟨2529,by decide⟩) := by
  have hs : atomSpan ⟨2529,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2529,by decide⟩ = (⟨28140272729,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2529,by decide⟩ = (⟨2198489,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2529_0_0j0
  · exact n2529_0_0j1
  · exact n2529_0_0j2
  · exact n2529_0_0j3
  · exact n2529_0_0j4
  · exact n2529_0_0j5
  · exact n2529_0_0j6
  · exact n2529_0_0j7
  · exact n2529_0_0j8
  · exact n2529_0_0j9
  · exact n2529_0_0j10
private theorem n2530_0_0j0 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2530_0_0v (by simp) n2530_0_0t0
private theorem n2530_0_0j1 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2530_0_0v (by simp) n2530_0_0t1
private theorem n2530_0_0j2 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2530_0_0v (by simp) n2530_0_0t2
private theorem n2530_0_0j3 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2530_0_0v (by simp) n2530_0_0t3
private theorem n2530_0_0j5 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2530_0_0v (by simp) n2530_0_0t5
private theorem n2530_0_0j6 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2530_0_0v (fun _ => activeSpan124) n2530_0_0t6
private theorem n2530_0_0j7 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2530_0_0v (by simp) n2530_0_0t7
private theorem n2530_0_0j8 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2530_0_0v (by simp) n2530_0_0t8
private theorem n2530_0_0j9 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2530_0_0v (by simp) n2530_0_0t9
private theorem n2530_0_0j4 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2530_valid endpointValue2531_valid endpointPass2530_4
private theorem n2530_0_0j10 : SpanFeatureComponent (atomOwner ⟨2530,by decide⟩) 124 (⟨2198489,3538944,by decide,by decide⟩ : ℚ) (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2530_valid endpointValue2531_valid endpointPass2530_10
theorem atomReplay2530 : Numerics.SpanFeatureBounds (atomOwner ⟨2530,by decide⟩) (atomSpan ⟨2530,by decide⟩) (atomLeft ⟨2530,by decide⟩) (atomRight ⟨2530,by decide⟩) := by
  have hs : atomSpan ⟨2530,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2530,by decide⟩ = (⟨2198489,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2530,by decide⟩ = (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2530_0_0j0
  · exact n2530_0_0j1
  · exact n2530_0_0j2
  · exact n2530_0_0j3
  · exact n2530_0_0j4
  · exact n2530_0_0j5
  · exact n2530_0_0j6
  · exact n2530_0_0j7
  · exact n2530_0_0j8
  · exact n2530_0_0j9
  · exact n2530_0_0j10
private theorem n2531_0_0j0 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2531_0_0v (by simp) n2531_0_0t0
private theorem n2531_0_0j1 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2531_0_0v (by simp) n2531_0_0t1
private theorem n2531_0_0j2 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2531_0_0v (by simp) n2531_0_0t2
private theorem n2531_0_0j3 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2531_0_0v (by simp) n2531_0_0t3
private theorem n2531_0_0j5 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2531_0_0v (by simp) n2531_0_0t5
private theorem n2531_0_0j6 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2531_0_0v (fun _ => activeSpan124) n2531_0_0t6
private theorem n2531_0_0j7 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2531_0_0v (by simp) n2531_0_0t7
private theorem n2531_0_0j8 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2531_0_0v (by simp) n2531_0_0t8
private theorem n2531_0_0j9 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2531_0_0v (by simp) n2531_0_0t9
private theorem n2531_0_0j4 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2531_valid endpointValue2532_valid endpointPass2531_4
private theorem n2531_0_0j10 : SpanFeatureComponent (atomOwner ⟨2531,by decide⟩) 124 (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2531_valid endpointValue2532_valid endpointPass2531_10
theorem atomReplay2531 : Numerics.SpanFeatureBounds (atomOwner ⟨2531,by decide⟩) (atomSpan ⟨2531,by decide⟩) (atomLeft ⟨2531,by decide⟩) (atomRight ⟨2531,by decide⟩) := by
  have hs : atomSpan ⟨2531,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2531,by decide⟩ = (⟨1042260981,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2531,by decide⟩ = (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2531_0_0j0
  · exact n2531_0_0j1
  · exact n2531_0_0j2
  · exact n2531_0_0j3
  · exact n2531_0_0j4
  · exact n2531_0_0j5
  · exact n2531_0_0j6
  · exact n2531_0_0j7
  · exact n2531_0_0j8
  · exact n2531_0_0j9
  · exact n2531_0_0j10
private theorem n2532_0_0j0 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2532_0_0v (by simp) n2532_0_0t0
private theorem n2532_0_0j1 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2532_0_0v (by simp) n2532_0_0t1
private theorem n2532_0_0j2 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2532_0_0v (by simp) n2532_0_0t2
private theorem n2532_0_0j3 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2532_0_0v (by simp) n2532_0_0t3
private theorem n2532_0_0j5 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2532_0_0v (by simp) n2532_0_0t5
private theorem n2532_0_0j6 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2532_0_0v (fun _ => activeSpan124) n2532_0_0t6
private theorem n2532_0_0j7 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2532_0_0v (by simp) n2532_0_0t7
private theorem n2532_0_0j8 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2532_0_0v (by simp) n2532_0_0t8
private theorem n2532_0_0j9 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2532_0_0v (by simp) n2532_0_0t9
private theorem n2532_0_0j4 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2532_valid endpointValue2533_valid endpointPass2532_4
private theorem n2532_0_0j10 : SpanFeatureComponent (atomOwner ⟨2532,by decide⟩) 124 (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2532_valid endpointValue2533_valid endpointPass2532_10
theorem atomReplay2532 : Numerics.SpanFeatureBounds (atomOwner ⟨2532,by decide⟩) (atomSpan ⟨2532,by decide⟩) (atomLeft ⟨2532,by decide⟩) (atomRight ⟨2532,by decide⟩) := by
  have hs : atomSpan ⟨2532,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2532,by decide⟩ = (⟨3517679323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2532,by decide⟩ = (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2532_0_0j0
  · exact n2532_0_0j1
  · exact n2532_0_0j2
  · exact n2532_0_0j3
  · exact n2532_0_0j4
  · exact n2532_0_0j5
  · exact n2532_0_0j6
  · exact n2532_0_0j7
  · exact n2532_0_0j8
  · exact n2532_0_0j9
  · exact n2532_0_0j10
private theorem n2533_0_0j0 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2533_0_0v (by simp) n2533_0_0t0
private theorem n2533_0_0j1 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2533_0_0v (by simp) n2533_0_0t1
private theorem n2533_0_0j2 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2533_0_0v (by simp) n2533_0_0t2
private theorem n2533_0_0j3 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2533_0_0v (by simp) n2533_0_0t3
private theorem n2533_0_0j5 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2533_0_0v (by simp) n2533_0_0t5
private theorem n2533_0_0j6 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2533_0_0v (fun _ => activeSpan124) n2533_0_0t6
private theorem n2533_0_0j7 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2533_0_0v (by simp) n2533_0_0t7
private theorem n2533_0_0j8 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2533_0_0v (by simp) n2533_0_0t8
private theorem n2533_0_0j9 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2533_0_0v (by simp) n2533_0_0t9
private theorem n2533_0_0j4 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2533_valid endpointValue2534_valid endpointPass2533_4
private theorem n2533_0_0j10 : SpanFeatureComponent (atomOwner ⟨2533,by decide⟩) 124 (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) (⟨16286003,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2533_valid endpointValue2534_valid endpointPass2533_10
theorem atomReplay2533 : Numerics.SpanFeatureBounds (atomOwner ⟨2533,by decide⟩) (atomSpan ⟨2533,by decide⟩) (atomLeft ⟨2533,by decide⟩) (atomRight ⟨2533,by decide⟩) := by
  have hs : atomSpan ⟨2533,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2533,by decide⟩ = (⟨5628364697,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2533,by decide⟩ = (⟨16286003,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2533_0_0j0
  · exact n2533_0_0j1
  · exact n2533_0_0j2
  · exact n2533_0_0j3
  · exact n2533_0_0j4
  · exact n2533_0_0j5
  · exact n2533_0_0j6
  · exact n2533_0_0j7
  · exact n2533_0_0j8
  · exact n2533_0_0j9
  · exact n2533_0_0j10
private theorem n2534_0_0j0 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2534_0_0v (by simp) n2534_0_0t0
private theorem n2534_0_0j1 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2534_0_0v (by simp) n2534_0_0t1
private theorem n2534_0_0j2 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2534_0_0v (by simp) n2534_0_0t2
private theorem n2534_0_0j3 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2534_0_0v (by simp) n2534_0_0t3
private theorem n2534_0_0j5 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2534_0_0v (by simp) n2534_0_0t5
private theorem n2534_0_0j6 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2534_0_0v (fun _ => activeSpan124) n2534_0_0t6
private theorem n2534_0_0j7 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2534_0_0v (by simp) n2534_0_0t7
private theorem n2534_0_0j8 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2534_0_0v (by simp) n2534_0_0t8
private theorem n2534_0_0j9 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2534_0_0v (by simp) n2534_0_0t9
private theorem n2534_0_0j4 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2534_valid endpointValue2535_valid endpointPass2534_4
private theorem n2534_0_0j10 : SpanFeatureComponent (atomOwner ⟨2534,by decide⟩) 124 (⟨16286003,26214400,by decide,by decide⟩ : ℚ) (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2534_valid endpointValue2535_valid endpointPass2534_10
theorem atomReplay2534 : Numerics.SpanFeatureBounds (atomOwner ⟨2534,by decide⟩) (atomSpan ⟨2534,by decide⟩) (atomLeft ⟨2534,by decide⟩) (atomRight ⟨2534,by decide⟩) := by
  have hs : atomSpan ⟨2534,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2534,by decide⟩ = (⟨16286003,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2534,by decide⟩ = (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2534_0_0j0
  · exact n2534_0_0j1
  · exact n2534_0_0j2
  · exact n2534_0_0j3
  · exact n2534_0_0j4
  · exact n2534_0_0j5
  · exact n2534_0_0j6
  · exact n2534_0_0j7
  · exact n2534_0_0j8
  · exact n2534_0_0j9
  · exact n2534_0_0j10
private theorem n2535_0_0j0 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2535_0_0v (by simp) n2535_0_0t0
private theorem n2535_0_0j1 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2535_0_0v (by simp) n2535_0_0t1
private theorem n2535_0_0j2 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2535_0_0v (by simp) n2535_0_0t2
private theorem n2535_0_0j3 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2535_0_0v (by simp) n2535_0_0t3
private theorem n2535_0_0j5 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2535_0_0v (by simp) n2535_0_0t5
private theorem n2535_0_0j6 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2535_0_0v (fun _ => activeSpan124) n2535_0_0t6
private theorem n2535_0_0j7 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2535_0_0v (by simp) n2535_0_0t7
private theorem n2535_0_0j8 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2535_0_0v (by simp) n2535_0_0t8
private theorem n2535_0_0j9 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2535_0_0v (by simp) n2535_0_0t9
private theorem n2535_0_0j4 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2535_valid endpointValue2536_valid endpointPass2535_4
private theorem n2535_0_0j10 : SpanFeatureComponent (atomOwner ⟨2535,by decide⟩) 124 (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2535_valid endpointValue2536_valid endpointPass2535_10
theorem atomReplay2535 : Numerics.SpanFeatureBounds (atomOwner ⟨2535,by decide⟩) (atomSpan ⟨2535,by decide⟩) (atomLeft ⟨2535,by decide⟩) (atomRight ⟨2535,by decide⟩) := by
  have hs : atomSpan ⟨2535,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2535,by decide⟩ = (⟨1125704147,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2535,by decide⟩ = (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2535_0_0j0
  · exact n2535_0_0j1
  · exact n2535_0_0j2
  · exact n2535_0_0j3
  · exact n2535_0_0j4
  · exact n2535_0_0j5
  · exact n2535_0_0j6
  · exact n2535_0_0j7
  · exact n2535_0_0j8
  · exact n2535_0_0j9
  · exact n2535_0_0j10
private theorem n2536_0_0j0 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2536_0_0v (by simp) n2536_0_0t0
private theorem n2536_0_0j1 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2536_0_0v (by simp) n2536_0_0t1
private theorem n2536_0_0j2 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2536_0_0v (by simp) n2536_0_0t2
private theorem n2536_0_0j3 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2536_0_0v (by simp) n2536_0_0t3
private theorem n2536_0_0j5 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2536_0_0v (by simp) n2536_0_0t5
private theorem n2536_0_0j6 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2536_0_0v (fun _ => activeSpan124) n2536_0_0t6
private theorem n2536_0_0j7 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2536_0_0v (by simp) n2536_0_0t7
private theorem n2536_0_0j8 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2536_0_0v (by simp) n2536_0_0t8
private theorem n2536_0_0j9 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2536_0_0v (by simp) n2536_0_0t9
private theorem n2536_0_0j4 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2536_valid endpointValue2537_valid endpointPass2536_4
private theorem n2536_0_0j10 : SpanFeatureComponent (atomOwner ⟨2536,by decide⟩) 124 (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2536_valid endpointValue2537_valid endpointPass2536_10
theorem atomReplay2536 : Numerics.SpanFeatureBounds (atomOwner ⟨2536,by decide⟩) (atomSpan ⟨2536,by decide⟩) (atomLeft ⟨2536,by decide⟩) (atomRight ⟨2536,by decide⟩) := by
  have hs : atomSpan ⟨2536,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2536,by decide⟩ = (⟨3517874369,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2536,by decide⟩ = (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2536_0_0j0
  · exact n2536_0_0j1
  · exact n2536_0_0j2
  · exact n2536_0_0j3
  · exact n2536_0_0j4
  · exact n2536_0_0j5
  · exact n2536_0_0j6
  · exact n2536_0_0j7
  · exact n2536_0_0j8
  · exact n2536_0_0j9
  · exact n2536_0_0j10
private theorem n2537_0_0j0 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2537_0_0v (by simp) n2537_0_0t0
private theorem n2537_0_0j1 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2537_0_0v (by simp) n2537_0_0t1
private theorem n2537_0_0j2 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2537_0_0v (by simp) n2537_0_0t2
private theorem n2537_0_0j3 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2537_0_0v (by simp) n2537_0_0t3
private theorem n2537_0_0j5 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2537_0_0v (by simp) n2537_0_0t5
private theorem n2537_0_0j6 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2537_0_0v (fun _ => activeSpan124) n2537_0_0t6
private theorem n2537_0_0j7 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2537_0_0v (by simp) n2537_0_0t7
private theorem n2537_0_0j8 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2537_0_0v (by simp) n2537_0_0t8
private theorem n2537_0_0j9 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2537_0_0v (by simp) n2537_0_0t9
private theorem n2537_0_0j4 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2537_valid endpointValue2538_valid endpointPass2537_4
private theorem n2537_0_0j10 : SpanFeatureComponent (atomOwner ⟨2537,by decide⟩) 124 (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) (⟨671,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2537_valid endpointValue2538_valid endpointPass2537_10
theorem atomReplay2537 : Numerics.SpanFeatureBounds (atomOwner ⟨2537,by decide⟩) (atomSpan ⟨2537,by decide⟩) (atomLeft ⟨2537,by decide⟩) (atomRight ⟨2537,by decide⟩) := by
  have hs : atomSpan ⟨2537,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2537,by decide⟩ = (⟨1042347667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2537,by decide⟩ = (⟨671,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2537_0_0j0
  · exact n2537_0_0j1
  · exact n2537_0_0j2
  · exact n2537_0_0j3
  · exact n2537_0_0j4
  · exact n2537_0_0j5
  · exact n2537_0_0j6
  · exact n2537_0_0j7
  · exact n2537_0_0j8
  · exact n2537_0_0j9
  · exact n2537_0_0j10
private theorem n2538_0_0j0 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2538_0_0v (by simp) n2538_0_0t0
private theorem n2538_0_0j1 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2538_0_0v (by simp) n2538_0_0t1
private theorem n2538_0_0j2 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2538_0_0v (by simp) n2538_0_0t2
private theorem n2538_0_0j3 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2538_0_0v (by simp) n2538_0_0t3
private theorem n2538_0_0j5 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2538_0_0v (by simp) n2538_0_0t5
private theorem n2538_0_0j6 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2538_0_0v (fun _ => activeSpan124) n2538_0_0t6
private theorem n2538_0_0j7 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2538_0_0v (by simp) n2538_0_0t7
private theorem n2538_0_0j8 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2538_0_0v (by simp) n2538_0_0t8
private theorem n2538_0_0j9 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2538_0_0v (by simp) n2538_0_0t9
private theorem n2538_0_0j4 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2538_valid endpointValue2539_valid endpointPass2538_4
private theorem n2538_0_0j10 : SpanFeatureComponent (atomOwner ⟨2538,by decide⟩) 124 (⟨671,1080,by decide,by decide⟩ : ℚ) (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2538_valid endpointValue2539_valid endpointPass2538_10
theorem atomReplay2538 : Numerics.SpanFeatureBounds (atomOwner ⟨2538,by decide⟩) (atomSpan ⟨2538,by decide⟩) (atomLeft ⟨2538,by decide⟩) (atomRight ⟨2538,by decide⟩) := by
  have hs : atomSpan ⟨2538,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2538,by decide⟩ = (⟨671,1080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2538,by decide⟩ = (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2538_0_0j0
  · exact n2538_0_0j1
  · exact n2538_0_0j2
  · exact n2538_0_0j3
  · exact n2538_0_0j4
  · exact n2538_0_0j5
  · exact n2538_0_0j6
  · exact n2538_0_0j7
  · exact n2538_0_0j8
  · exact n2538_0_0j9
  · exact n2538_0_0j10
private theorem n2539_0_0j0 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2539_0_0v (by simp) n2539_0_0t0
private theorem n2539_0_0j1 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2539_0_0v (by simp) n2539_0_0t1
private theorem n2539_0_0j2 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2539_0_0v (by simp) n2539_0_0t2
private theorem n2539_0_0j3 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2539_0_0v (by simp) n2539_0_0t3
private theorem n2539_0_0j5 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2539_0_0v (by simp) n2539_0_0t5
private theorem n2539_0_0j6 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2539_0_0v (fun _ => activeSpan124) n2539_0_0t6
private theorem n2539_0_0j7 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2539_0_0v (by simp) n2539_0_0t7
private theorem n2539_0_0j8 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2539_0_0v (by simp) n2539_0_0t8
private theorem n2539_0_0j9 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2539_0_0v (by simp) n2539_0_0t9
private theorem n2539_0_0j4 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2539_valid endpointValue2540_valid endpointPass2539_4
private theorem n2539_0_0j10 : SpanFeatureComponent (atomOwner ⟨2539,by decide⟩) 124 (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) (⟨5211957,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2539_valid endpointValue2540_valid endpointPass2539_10
theorem atomReplay2539 : Numerics.SpanFeatureBounds (atomOwner ⟨2539,by decide⟩) (atomSpan ⟨2539,by decide⟩) (atomLeft ⟨2539,by decide⟩) (atomRight ⟨2539,by decide⟩) := by
  have hs : atomSpan ⟨2539,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2539,by decide⟩ = (⟨28144173439,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2539,by decide⟩ = (⟨5211957,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2539_0_0j0
  · exact n2539_0_0j1
  · exact n2539_0_0j2
  · exact n2539_0_0j3
  · exact n2539_0_0j4
  · exact n2539_0_0j5
  · exact n2539_0_0j6
  · exact n2539_0_0j7
  · exact n2539_0_0j8
  · exact n2539_0_0j9
  · exact n2539_0_0j10
private theorem n2540_0_0j0 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2540_0_0v (by simp) n2540_0_0t0
private theorem n2540_0_0j1 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2540_0_0v (by simp) n2540_0_0t1
private theorem n2540_0_0j2 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2540_0_0v (by simp) n2540_0_0t2
private theorem n2540_0_0j3 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2540_0_0v (by simp) n2540_0_0t3
private theorem n2540_0_0j5 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2540_0_0v (by simp) n2540_0_0t5
private theorem n2540_0_0j6 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2540_0_0v (fun _ => activeSpan124) n2540_0_0t6
private theorem n2540_0_0j7 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2540_0_0v (by simp) n2540_0_0t7
private theorem n2540_0_0j8 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2540_0_0v (by simp) n2540_0_0t8
private theorem n2540_0_0j9 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2540_0_0v (by simp) n2540_0_0t9
private theorem n2540_0_0j4 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2540_valid endpointValue2541_valid endpointPass2540_4
private theorem n2540_0_0j10 : SpanFeatureComponent (atomOwner ⟨2540,by decide⟩) 124 (⟨5211957,8388608,by decide,by decide⟩ : ℚ) (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2540_valid endpointValue2541_valid endpointPass2540_10
theorem atomReplay2540 : Numerics.SpanFeatureBounds (atomOwner ⟨2540,by decide⟩) (atomSpan ⟨2540,by decide⟩) (atomLeft ⟨2540,by decide⟩) (atomRight ⟨2540,by decide⟩) := by
  have hs : atomSpan ⟨2540,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2540,by decide⟩ = (⟨5211957,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2540,by decide⟩ = (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2540_0_0j0
  · exact n2540_0_0j1
  · exact n2540_0_0j2
  · exact n2540_0_0j3
  · exact n2540_0_0j4
  · exact n2540_0_0j5
  · exact n2540_0_0j6
  · exact n2540_0_0j7
  · exact n2540_0_0j8
  · exact n2540_0_0j9
  · exact n2540_0_0j10
private theorem n2541_0_0j0 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2541_0_0v (by simp) n2541_0_0t0
private theorem n2541_0_0j1 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2541_0_0v (by simp) n2541_0_0t1
private theorem n2541_0_0j2 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2541_0_0v (by simp) n2541_0_0t2
private theorem n2541_0_0j3 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2541_0_0v (by simp) n2541_0_0t3
private theorem n2541_0_0j5 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2541_0_0v (by simp) n2541_0_0t5
private theorem n2541_0_0j6 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2541_0_0v (fun _ => activeSpan124) n2541_0_0t6
private theorem n2541_0_0j7 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2541_0_0v (by simp) n2541_0_0t7
private theorem n2541_0_0j8 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2541_0_0v (by simp) n2541_0_0t8
private theorem n2541_0_0j9 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2541_0_0v (by simp) n2541_0_0t9
private theorem n2541_0_0j4 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2541_valid endpointValue2542_valid endpointPass2541_4
private theorem n2541_0_0j10 : SpanFeatureComponent (atomOwner ⟨2541,by decide⟩) 124 (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) (⟨439771231,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2541_valid endpointValue2542_valid endpointPass2541_10
theorem atomReplay2541 : Numerics.SpanFeatureBounds (atomOwner ⟨2541,by decide⟩) (atomSpan ⟨2541,by decide⟩) (atomLeft ⟨2541,by decide⟩) (atomRight ⟨2541,by decide⟩) := by
  have hs : atomSpan ⟨2541,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2541,by decide⟩ = (⟨28144962917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2541,by decide⟩ = (⟨439771231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2541_0_0j0
  · exact n2541_0_0j1
  · exact n2541_0_0j2
  · exact n2541_0_0j3
  · exact n2541_0_0j4
  · exact n2541_0_0j5
  · exact n2541_0_0j6
  · exact n2541_0_0j7
  · exact n2541_0_0j8
  · exact n2541_0_0j9
  · exact n2541_0_0j10
private theorem n2542_0_0j0 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2542_0_0v (by simp) n2542_0_0t0
private theorem n2542_0_0j1 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2542_0_0v (by simp) n2542_0_0t1
private theorem n2542_0_0j2 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2542_0_0v (by simp) n2542_0_0t2
private theorem n2542_0_0j3 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2542_0_0v (by simp) n2542_0_0t3
private theorem n2542_0_0j5 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2542_0_0v (by simp) n2542_0_0t5
private theorem n2542_0_0j6 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2542_0_0v (fun _ => activeSpan124) n2542_0_0t6
private theorem n2542_0_0j7 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2542_0_0v (by simp) n2542_0_0t7
private theorem n2542_0_0j8 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2542_0_0v (by simp) n2542_0_0t8
private theorem n2542_0_0j9 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2542_0_0v (by simp) n2542_0_0t9
private theorem n2542_0_0j4 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2542_valid endpointValue2543_valid endpointPass2542_4
private theorem n2542_0_0j10 : SpanFeatureComponent (atomOwner ⟨2542,by decide⟩) 124 (⟨439771231,707788800,by decide,by decide⟩ : ℚ) (⟨208487077,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2542_valid endpointValue2543_valid endpointPass2542_10
theorem atomReplay2542 : Numerics.SpanFeatureBounds (atomOwner ⟨2542,by decide⟩) (atomSpan ⟨2542,by decide⟩) (atomLeft ⟨2542,by decide⟩) (atomRight ⟨2542,by decide⟩) := by
  have hs : atomSpan ⟨2542,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2542,by decide⟩ = (⟨439771231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2542,by decide⟩ = (⟨208487077,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2542_0_0j0
  · exact n2542_0_0j1
  · exact n2542_0_0j2
  · exact n2542_0_0j3
  · exact n2542_0_0j4
  · exact n2542_0_0j5
  · exact n2542_0_0j6
  · exact n2542_0_0j7
  · exact n2542_0_0j8
  · exact n2542_0_0j9
  · exact n2542_0_0j10
private theorem n2543_0_0j0 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2543_0_0v (by simp) n2543_0_0t0
private theorem n2543_0_0j1 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2543_0_0v (by simp) n2543_0_0t1
private theorem n2543_0_0j2 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2543_0_0v (by simp) n2543_0_0t2
private theorem n2543_0_0j3 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2543_0_0v (by simp) n2543_0_0t3
private theorem n2543_0_0j5 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2543_0_0v (by simp) n2543_0_0t5
private theorem n2543_0_0j6 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2543_0_0v (fun _ => activeSpan124) n2543_0_0t6
private theorem n2543_0_0j7 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2543_0_0v (by simp) n2543_0_0t7
private theorem n2543_0_0j8 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2543_0_0v (by simp) n2543_0_0t8
private theorem n2543_0_0j9 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2543_0_0v (by simp) n2543_0_0t9
private theorem n2543_0_0j4 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2543_valid endpointValue2544_valid endpointPass2543_4
private theorem n2543_0_0j10 : SpanFeatureComponent (atomOwner ⟨2543,by decide⟩) 124 (⟨208487077,335544320,by decide,by decide⟩ : ℚ) (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2543_valid endpointValue2544_valid endpointPass2543_10
theorem atomReplay2543 : Numerics.SpanFeatureBounds (atomOwner ⟨2543,by decide⟩) (atomSpan ⟨2543,by decide⟩) (atomLeft ⟨2543,by decide⟩) (atomRight ⟨2543,by decide⟩) := by
  have hs : atomSpan ⟨2543,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2543,by decide⟩ = (⟨208487077,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2543,by decide⟩ = (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2543_0_0j0
  · exact n2543_0_0j1
  · exact n2543_0_0j2
  · exact n2543_0_0j3
  · exact n2543_0_0j4
  · exact n2543_0_0j5
  · exact n2543_0_0j6
  · exact n2543_0_0j7
  · exact n2543_0_0j8
  · exact n2543_0_0j9
  · exact n2543_0_0j10
private theorem n2544_0_0j0 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2544_0_0v (by simp) n2544_0_0t0
private theorem n2544_0_0j1 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2544_0_0v (by simp) n2544_0_0t1
private theorem n2544_0_0j2 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2544_0_0v (by simp) n2544_0_0t2
private theorem n2544_0_0j3 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2544_0_0v (by simp) n2544_0_0t3
private theorem n2544_0_0j5 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2544_0_0v (by simp) n2544_0_0t5
private theorem n2544_0_0j6 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2544_0_0v (fun _ => activeSpan124) n2544_0_0t6
private theorem n2544_0_0j7 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2544_0_0v (by simp) n2544_0_0t7
private theorem n2544_0_0j8 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2544_0_0v (by simp) n2544_0_0t8
private theorem n2544_0_0j9 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2544_0_0v (by simp) n2544_0_0t9
private theorem n2544_0_0j4 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2544_valid endpointValue2545_valid endpointPass2544_4
private theorem n2544_0_0j10 : SpanFeatureComponent (atomOwner ⟨2544,by decide⟩) 124 (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2544_valid endpointValue2545_valid endpointPass2544_10
theorem atomReplay2544 : Numerics.SpanFeatureBounds (atomOwner ⟨2544,by decide⟩) (atomSpan ⟨2544,by decide⟩) (atomLeft ⟨2544,by decide⟩) (atomRight ⟨2544,by decide⟩) := by
  have hs : atomSpan ⟨2544,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2544,by decide⟩ = (⟨3518269093,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2544,by decide⟩ = (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2544_0_0j0
  · exact n2544_0_0j1
  · exact n2544_0_0j2
  · exact n2544_0_0j3
  · exact n2544_0_0j4
  · exact n2544_0_0j5
  · exact n2544_0_0j6
  · exact n2544_0_0j7
  · exact n2544_0_0j8
  · exact n2544_0_0j9
  · exact n2544_0_0j10
private theorem n2545_0_0j0 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2545_0_0v (by simp) n2545_0_0t0
private theorem n2545_0_0j1 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2545_0_0v (by simp) n2545_0_0t1
private theorem n2545_0_0j2 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2545_0_0v (by simp) n2545_0_0t2
private theorem n2545_0_0j3 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2545_0_0v (by simp) n2545_0_0t3
private theorem n2545_0_0j5 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2545_0_0v (by simp) n2545_0_0t5
private theorem n2545_0_0j6 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2545_0_0v (fun _ => activeSpan124) n2545_0_0t6
private theorem n2545_0_0j7 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2545_0_0v (by simp) n2545_0_0t7
private theorem n2545_0_0j8 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2545_0_0v (by simp) n2545_0_0t8
private theorem n2545_0_0j9 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2545_0_0v (by simp) n2545_0_0t9
private theorem n2545_0_0j4 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2545_valid endpointValue2546_valid endpointPass2545_4
private theorem n2545_0_0j10 : SpanFeatureComponent (atomOwner ⟨2545,by decide⟩) 124 (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) (⟨2036093,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2545_valid endpointValue2546_valid endpointPass2545_10
theorem atomReplay2545 : Numerics.SpanFeatureBounds (atomOwner ⟨2545,by decide⟩) (atomSpan ⟨2545,by decide⟩) (atomLeft ⟨2545,by decide⟩) (atomRight ⟨2545,by decide⟩) := by
  have hs : atomSpan ⟨2545,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2545,by decide⟩ = (⟨1125862033,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2545,by decide⟩ = (⟨2036093,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2545_0_0j0
  · exact n2545_0_0j1
  · exact n2545_0_0j2
  · exact n2545_0_0j3
  · exact n2545_0_0j4
  · exact n2545_0_0j5
  · exact n2545_0_0j6
  · exact n2545_0_0j7
  · exact n2545_0_0j8
  · exact n2545_0_0j9
  · exact n2545_0_0j10
private theorem n2546_0_0j0 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2546_0_0v (by simp) n2546_0_0t0
private theorem n2546_0_0j1 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2546_0_0v (by simp) n2546_0_0t1
private theorem n2546_0_0j2 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2546_0_0v (by simp) n2546_0_0t2
private theorem n2546_0_0j3 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2546_0_0v (by simp) n2546_0_0t3
private theorem n2546_0_0j5 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2546_0_0v (by simp) n2546_0_0t5
private theorem n2546_0_0j6 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2546_0_0v (fun _ => activeSpan124) n2546_0_0t6
private theorem n2546_0_0j7 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2546_0_0v (by simp) n2546_0_0t7
private theorem n2546_0_0j8 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2546_0_0v (by simp) n2546_0_0t8
private theorem n2546_0_0j9 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2546_0_0v (by simp) n2546_0_0t9
private theorem n2546_0_0j4 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2546_valid endpointValue2547_valid endpointPass2546_4
private theorem n2546_0_0j10 : SpanFeatureComponent (atomOwner ⟨2546,by decide⟩) 124 (⟨2036093,3276800,by decide,by decide⟩ : ℚ) (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2546_valid endpointValue2547_valid endpointPass2546_10
theorem atomReplay2546 : Numerics.SpanFeatureBounds (atomOwner ⟨2546,by decide⟩) (atomSpan ⟨2546,by decide⟩) (atomLeft ⟨2546,by decide⟩) (atomRight ⟨2546,by decide⟩) := by
  have hs : atomSpan ⟨2546,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2546,by decide⟩ = (⟨2036093,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2546,by decide⟩ = (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2546_0_0j0
  · exact n2546_0_0j1
  · exact n2546_0_0j2
  · exact n2546_0_0j3
  · exact n2546_0_0j4
  · exact n2546_0_0j5
  · exact n2546_0_0j6
  · exact n2546_0_0j7
  · exact n2546_0_0j8
  · exact n2546_0_0j9
  · exact n2546_0_0j10
private theorem n2547_0_0j0 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2547_0_0v (by simp) n2547_0_0t0
private theorem n2547_0_0j1 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2547_0_0v (by simp) n2547_0_0t1
private theorem n2547_0_0j2 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2547_0_0v (by simp) n2547_0_0t2
private theorem n2547_0_0j3 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2547_0_0v (by simp) n2547_0_0t3
private theorem n2547_0_0j5 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2547_0_0v (by simp) n2547_0_0t5
private theorem n2547_0_0j6 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2547_0_0v (fun _ => activeSpan124) n2547_0_0t6
private theorem n2547_0_0j7 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2547_0_0v (by simp) n2547_0_0t7
private theorem n2547_0_0j8 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2547_0_0v (by simp) n2547_0_0t8
private theorem n2547_0_0j9 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2547_0_0v (by simp) n2547_0_0t9
private theorem n2547_0_0j4 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2547_valid endpointValue2548_valid endpointPass2547_4
private theorem n2547_0_0j10 : SpanFeatureComponent (atomOwner ⟨2547,by decide⟩) 124 (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) (⟨140738747,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2547_valid endpointValue2548_valid endpointPass2547_10
theorem atomReplay2547 : Numerics.SpanFeatureBounds (atomOwner ⟨2547,by decide⟩) (atomSpan ⟨2547,by decide⟩) (atomLeft ⟨2547,by decide⟩) (atomRight ⟨2547,by decide⟩) := by
  have hs : atomSpan ⟨2547,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2547,by decide⟩ = (⟨28147349159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2547,by decide⟩ = (⟨140738747,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2547_0_0j0
  · exact n2547_0_0j1
  · exact n2547_0_0j2
  · exact n2547_0_0j3
  · exact n2547_0_0j4
  · exact n2547_0_0j5
  · exact n2547_0_0j6
  · exact n2547_0_0j7
  · exact n2547_0_0j8
  · exact n2547_0_0j9
  · exact n2547_0_0j10
private theorem n2548_0_0j0 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2548_0_0v (by simp) n2548_0_0t0
private theorem n2548_0_0j1 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2548_0_0v (by simp) n2548_0_0t1
private theorem n2548_0_0j2 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2548_0_0v (by simp) n2548_0_0t2
private theorem n2548_0_0j3 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2548_0_0v (by simp) n2548_0_0t3
private theorem n2548_0_0j5 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2548_0_0v (by simp) n2548_0_0t5
private theorem n2548_0_0j6 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2548_0_0v (fun _ => activeSpan124) n2548_0_0t6
private theorem n2548_0_0j7 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2548_0_0v (by simp) n2548_0_0t7
private theorem n2548_0_0j8 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2548_0_0v (by simp) n2548_0_0t8
private theorem n2548_0_0j9 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2548_0_0v (by simp) n2548_0_0t9
private theorem n2548_0_0j4 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2548_valid endpointValue2549_valid endpointPass2548_4
private theorem n2548_0_0j10 : SpanFeatureComponent (atomOwner ⟨2548,by decide⟩) 124 (⟨140738747,226492416,by decide,by decide⟩ : ℚ) (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2548_valid endpointValue2549_valid endpointPass2548_10
theorem atomReplay2548 : Numerics.SpanFeatureBounds (atomOwner ⟨2548,by decide⟩) (atomSpan ⟨2548,by decide⟩) (atomLeft ⟨2548,by decide⟩) (atomRight ⟨2548,by decide⟩) := by
  have hs : atomSpan ⟨2548,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2548,by decide⟩ = (⟨140738747,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2548,by decide⟩ = (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2548_0_0j0
  · exact n2548_0_0j1
  · exact n2548_0_0j2
  · exact n2548_0_0j3
  · exact n2548_0_0j4
  · exact n2548_0_0j5
  · exact n2548_0_0j6
  · exact n2548_0_0j7
  · exact n2548_0_0j8
  · exact n2548_0_0j9
  · exact n2548_0_0j10
private theorem n2549_0_0j0 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2549_0_0v (by simp) n2549_0_0t0
private theorem n2549_0_0j1 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2549_0_0v (by simp) n2549_0_0t1
private theorem n2549_0_0j2 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2549_0_0v (by simp) n2549_0_0t2
private theorem n2549_0_0j3 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2549_0_0v (by simp) n2549_0_0t3
private theorem n2549_0_0j5 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2549_0_0v (by simp) n2549_0_0t5
private theorem n2549_0_0j6 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2549_0_0v (fun _ => activeSpan124) n2549_0_0t6
private theorem n2549_0_0j7 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2549_0_0v (by simp) n2549_0_0t7
private theorem n2549_0_0j8 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2549_0_0v (by simp) n2549_0_0t8
private theorem n2549_0_0j9 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2549_0_0v (by simp) n2549_0_0t9
private theorem n2549_0_0j4 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2549_valid endpointValue2550_valid endpointPass2549_4
private theorem n2549_0_0j10 : SpanFeatureComponent (atomOwner ⟨2549,by decide⟩) 124 (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) (⟨17592845,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2549_valid endpointValue2550_valid endpointPass2549_10
theorem atomReplay2549 : Numerics.SpanFeatureBounds (atomOwner ⟨2549,by decide⟩) (atomSpan ⟨2549,by decide⟩) (atomLeft ⟨2549,by decide⟩) (atomRight ⟨2549,by decide⟩) := by
  have hs : atomSpan ⟨2549,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2549,by decide⟩ = (⟨1042524087,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2549,by decide⟩ = (⟨17592845,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2549_0_0j0
  · exact n2549_0_0j1
  · exact n2549_0_0j2
  · exact n2549_0_0j3
  · exact n2549_0_0j4
  · exact n2549_0_0j5
  · exact n2549_0_0j6
  · exact n2549_0_0j7
  · exact n2549_0_0j8
  · exact n2549_0_0j9
  · exact n2549_0_0j10
private theorem n2550_0_0j0 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2550_0_0v (by simp) n2550_0_0t0
private theorem n2550_0_0j1 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2550_0_0v (by simp) n2550_0_0t1
private theorem n2550_0_0j2 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2550_0_0v (by simp) n2550_0_0t2
private theorem n2550_0_0j3 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2550_0_0v (by simp) n2550_0_0t3
private theorem n2550_0_0j5 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2550_0_0v (by simp) n2550_0_0t5
private theorem n2550_0_0j6 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2550_0_0v (fun _ => activeSpan124) n2550_0_0t6
private theorem n2550_0_0j7 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2550_0_0v (by simp) n2550_0_0t7
private theorem n2550_0_0j8 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2550_0_0v (by simp) n2550_0_0t8
private theorem n2550_0_0j9 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2550_0_0v (by simp) n2550_0_0t9
private theorem n2550_0_0j4 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2550_valid endpointValue2551_valid endpointPass2550_4
private theorem n2550_0_0j10 : SpanFeatureComponent (atomOwner ⟨2550,by decide⟩) 124 (⟨17592845,28311552,by decide,by decide⟩ : ℚ) (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2550_valid endpointValue2551_valid endpointPass2550_10
theorem atomReplay2550 : Numerics.SpanFeatureBounds (atomOwner ⟨2550,by decide⟩) (atomSpan ⟨2550,by decide⟩) (atomLeft ⟨2550,by decide⟩) (atomRight ⟨2550,by decide⟩) := by
  have hs : atomSpan ⟨2550,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2550,by decide⟩ = (⟨17592845,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2550,by decide⟩ = (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2550_0_0j0
  · exact n2550_0_0j1
  · exact n2550_0_0j2
  · exact n2550_0_0j3
  · exact n2550_0_0j4
  · exact n2550_0_0j5
  · exact n2550_0_0j6
  · exact n2550_0_0j7
  · exact n2550_0_0j8
  · exact n2550_0_0j9
  · exact n2550_0_0j10
private theorem n2551_0_0j0 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2551_0_0v (by simp) n2551_0_0t0
private theorem n2551_0_0j1 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2551_0_0v (by simp) n2551_0_0t1
private theorem n2551_0_0j2 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2551_0_0v (by simp) n2551_0_0t2
private theorem n2551_0_0j3 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2551_0_0v (by simp) n2551_0_0t3
private theorem n2551_0_0j5 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2551_0_0v (by simp) n2551_0_0t5
private theorem n2551_0_0j6 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2551_0_0v (fun _ => activeSpan124) n2551_0_0t6
private theorem n2551_0_0j7 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2551_0_0v (by simp) n2551_0_0t7
private theorem n2551_0_0j8 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2551_0_0v (by simp) n2551_0_0t8
private theorem n2551_0_0j9 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2551_0_0v (by simp) n2551_0_0t9
private theorem n2551_0_0j4 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2551_valid endpointValue2552_valid endpointPass2551_4
private theorem n2551_0_0j10 : SpanFeatureComponent (atomOwner ⟨2551,by decide⟩) 124 (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) (⟨130321099,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2551_valid endpointValue2552_valid endpointPass2551_10
theorem atomReplay2551 : Numerics.SpanFeatureBounds (atomOwner ⟨2551,by decide⟩) (atomSpan ⟨2551,by decide⟩) (atomLeft ⟨2551,by decide⟩) (atomRight ⟨2551,by decide⟩) := by
  have hs : atomSpan ⟨2551,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2551,by decide⟩ = (⟨28148954347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2551,by decide⟩ = (⟨130321099,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2551_0_0j0
  · exact n2551_0_0j1
  · exact n2551_0_0j2
  · exact n2551_0_0j3
  · exact n2551_0_0j4
  · exact n2551_0_0j5
  · exact n2551_0_0j6
  · exact n2551_0_0j7
  · exact n2551_0_0j8
  · exact n2551_0_0j9
  · exact n2551_0_0j10
private theorem n2552_0_0j0 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2552_0_0v (by simp) n2552_0_0t0
private theorem n2552_0_0j1 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2552_0_0v (by simp) n2552_0_0t1
private theorem n2552_0_0j2 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2552_0_0v (by simp) n2552_0_0t2
private theorem n2552_0_0j3 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2552_0_0v (by simp) n2552_0_0t3
private theorem n2552_0_0j5 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2552_0_0v (by simp) n2552_0_0t5
private theorem n2552_0_0j6 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2552_0_0v (fun _ => activeSpan124) n2552_0_0t6
private theorem n2552_0_0j7 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2552_0_0v (by simp) n2552_0_0t7
private theorem n2552_0_0j8 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2552_0_0v (by simp) n2552_0_0t8
private theorem n2552_0_0j9 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2552_0_0v (by simp) n2552_0_0t9
private theorem n2552_0_0j4 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2552_valid endpointValue2553_valid endpointPass2552_4
private theorem n2552_0_0j10 : SpanFeatureComponent (atomOwner ⟨2552,by decide⟩) 124 (⟨130321099,209715200,by decide,by decide⟩ : ℚ) (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2552_valid endpointValue2553_valid endpointPass2552_10
theorem atomReplay2552 : Numerics.SpanFeatureBounds (atomOwner ⟨2552,by decide⟩) (atomSpan ⟨2552,by decide⟩) (atomLeft ⟨2552,by decide⟩) (atomRight ⟨2552,by decide⟩) := by
  have hs : atomSpan ⟨2552,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2552,by decide⟩ = (⟨130321099,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2552,by decide⟩ = (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2552_0_0j0
  · exact n2552_0_0j1
  · exact n2552_0_0j2
  · exact n2552_0_0j3
  · exact n2552_0_0j4
  · exact n2552_0_0j5
  · exact n2552_0_0j6
  · exact n2552_0_0j7
  · exact n2552_0_0j8
  · exact n2552_0_0j9
  · exact n2552_0_0j10
private theorem n2553_0_0j0 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2553_0_0v (by simp) n2553_0_0t0
private theorem n2553_0_0j1 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2553_0_0v (by simp) n2553_0_0t1
private theorem n2553_0_0j2 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2553_0_0v (by simp) n2553_0_0t2
private theorem n2553_0_0j3 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2553_0_0v (by simp) n2553_0_0t3
private theorem n2553_0_0j5 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2553_0_0v (by simp) n2553_0_0t5
private theorem n2553_0_0j6 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2553_0_0v (fun _ => activeSpan124) n2553_0_0t6
private theorem n2553_0_0j7 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2553_0_0v (by simp) n2553_0_0t7
private theorem n2553_0_0j8 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2553_0_0v (by simp) n2553_0_0t8
private theorem n2553_0_0j9 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2553_0_0v (by simp) n2553_0_0t9
private theorem n2553_0_0j4 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2553_valid endpointValue2554_valid endpointPass2553_4
private theorem n2553_0_0j10 : SpanFeatureComponent (atomOwner ⟨2553,by decide⟩) 124 (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) (⟨6872599,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2553_valid endpointValue2554_valid endpointPass2553_10
theorem atomReplay2553 : Numerics.SpanFeatureBounds (atomOwner ⟨2553,by decide⟩) (atomSpan ⟨2553,by decide⟩) (atomLeft ⟨2553,by decide⟩) (atomRight ⟨2553,by decide⟩) := by
  have hs : atomSpan ⟨2553,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2553,by decide⟩ = (⟨5629952221,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2553,by decide⟩ = (⟨6872599,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2553_0_0j0
  · exact n2553_0_0j1
  · exact n2553_0_0j2
  · exact n2553_0_0j3
  · exact n2553_0_0j4
  · exact n2553_0_0j5
  · exact n2553_0_0j6
  · exact n2553_0_0j7
  · exact n2553_0_0j8
  · exact n2553_0_0j9
  · exact n2553_0_0j10
private theorem n2554_0_0j0 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2554_0_0v (by simp) n2554_0_0t0
private theorem n2554_0_0j1 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2554_0_0v (by simp) n2554_0_0t1
private theorem n2554_0_0j2 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2554_0_0v (by simp) n2554_0_0t2
private theorem n2554_0_0j3 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2554_0_0v (by simp) n2554_0_0t3
private theorem n2554_0_0j5 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2554_0_0v (by simp) n2554_0_0t5
private theorem n2554_0_0j6 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2554_0_0v (fun _ => activeSpan124) n2554_0_0t6
private theorem n2554_0_0j7 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2554_0_0v (by simp) n2554_0_0t7
private theorem n2554_0_0j8 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2554_0_0v (by simp) n2554_0_0t8
private theorem n2554_0_0j9 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2554_0_0v (by simp) n2554_0_0t9
private theorem n2554_0_0j4 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2554_valid endpointValue2555_valid endpointPass2554_4
private theorem n2554_0_0j10 : SpanFeatureComponent (atomOwner ⟨2554,by decide⟩) 124 (⟨6872599,11059200,by decide,by decide⟩ : ℚ) (⟨41704549,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2554_valid endpointValue2555_valid endpointPass2554_10
theorem atomReplay2554 : Numerics.SpanFeatureBounds (atomOwner ⟨2554,by decide⟩) (atomSpan ⟨2554,by decide⟩) (atomLeft ⟨2554,by decide⟩) (atomRight ⟨2554,by decide⟩) := by
  have hs : atomSpan ⟨2554,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2554,by decide⟩ = (⟨6872599,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2554,by decide⟩ = (⟨41704549,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2554_0_0j0
  · exact n2554_0_0j1
  · exact n2554_0_0j2
  · exact n2554_0_0j3
  · exact n2554_0_0j4
  · exact n2554_0_0j5
  · exact n2554_0_0j6
  · exact n2554_0_0j7
  · exact n2554_0_0j8
  · exact n2554_0_0j9
  · exact n2554_0_0j10
private theorem n2555_0_0j0 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2555_0_0v (by simp) n2555_0_0t0
private theorem n2555_0_0j1 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2555_0_0v (by simp) n2555_0_0t1
private theorem n2555_0_0j2 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2555_0_0v (by simp) n2555_0_0t2
private theorem n2555_0_0j3 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2555_0_0v (by simp) n2555_0_0t3
private theorem n2555_0_0j5 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2555_0_0v (by simp) n2555_0_0t5
private theorem n2555_0_0j6 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2555_0_0v (fun _ => activeSpan124) n2555_0_0t6
private theorem n2555_0_0j7 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2555_0_0v (by simp) n2555_0_0t7
private theorem n2555_0_0j8 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2555_0_0v (by simp) n2555_0_0t8
private theorem n2555_0_0j9 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2555_0_0v (by simp) n2555_0_0t9
private theorem n2555_0_0j4 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2555_valid endpointValue2556_valid endpointPass2555_4
private theorem n2555_0_0j10 : SpanFeatureComponent (atomOwner ⟨2555,by decide⟩) 124 (⟨41704549,67108864,by decide,by decide⟩ : ℚ) (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2555_valid endpointValue2556_valid endpointPass2555_10
theorem atomReplay2555 : Numerics.SpanFeatureBounds (atomOwner ⟨2555,by decide⟩) (atomSpan ⟨2555,by decide⟩) (atomLeft ⟨2555,by decide⟩) (atomRight ⟨2555,by decide⟩) := by
  have hs : atomSpan ⟨2555,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2555,by decide⟩ = (⟨41704549,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2555,by decide⟩ = (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2555_0_0j0
  · exact n2555_0_0j1
  · exact n2555_0_0j2
  · exact n2555_0_0j3
  · exact n2555_0_0j4
  · exact n2555_0_0j5
  · exact n2555_0_0j6
  · exact n2555_0_0j7
  · exact n2555_0_0j8
  · exact n2555_0_0j9
  · exact n2555_0_0j10
private theorem n2556_0_0j0 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2556_0_0v (by simp) n2556_0_0t0
private theorem n2556_0_0j1 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2556_0_0v (by simp) n2556_0_0t1
private theorem n2556_0_0j2 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2556_0_0v (by simp) n2556_0_0t2
private theorem n2556_0_0j3 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2556_0_0v (by simp) n2556_0_0t3
private theorem n2556_0_0j5 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2556_0_0v (by simp) n2556_0_0t5
private theorem n2556_0_0j6 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2556_0_0v (fun _ => activeSpan124) n2556_0_0t6
private theorem n2556_0_0j7 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2556_0_0v (by simp) n2556_0_0t7
private theorem n2556_0_0j8 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2556_0_0v (by simp) n2556_0_0t8
private theorem n2556_0_0j9 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2556_0_0v (by simp) n2556_0_0t9
private theorem n2556_0_0j4 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2556_valid endpointValue2557_valid endpointPass2556_4
private theorem n2556_0_0j10 : SpanFeatureComponent (atomOwner ⟨2556,by decide⟩) 124 (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2556_valid endpointValue2557_valid endpointPass2556_10
theorem atomReplay2556 : Numerics.SpanFeatureBounds (atomOwner ⟨2556,by decide⟩) (atomSpan ⟨2556,by decide⟩) (atomLeft ⟨2556,by decide⟩) (atomRight ⟨2556,by decide⟩) := by
  have hs : atomSpan ⟨2556,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2556,by decide⟩ = (⟨3518872039,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2556,by decide⟩ = (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2556_0_0j0
  · exact n2556_0_0j1
  · exact n2556_0_0j2
  · exact n2556_0_0j3
  · exact n2556_0_0j4
  · exact n2556_0_0j5
  · exact n2556_0_0j6
  · exact n2556_0_0j7
  · exact n2556_0_0j8
  · exact n2556_0_0j9
  · exact n2556_0_0j10
private theorem n2557_0_0j0 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2557_0_0v (by simp) n2557_0_0t0
private theorem n2557_0_0j1 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2557_0_0v (by simp) n2557_0_0t1
private theorem n2557_0_0j2 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2557_0_0v (by simp) n2557_0_0t2
private theorem n2557_0_0j3 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2557_0_0v (by simp) n2557_0_0t3
private theorem n2557_0_0j5 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2557_0_0v (by simp) n2557_0_0t5
private theorem n2557_0_0j6 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2557_0_0v (fun _ => activeSpan124) n2557_0_0t6
private theorem n2557_0_0j7 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2557_0_0v (by simp) n2557_0_0t7
private theorem n2557_0_0j8 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2557_0_0v (by simp) n2557_0_0t8
private theorem n2557_0_0j9 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2557_0_0v (by simp) n2557_0_0t9
private theorem n2557_0_0j4 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2557_valid endpointValue2558_valid endpointPass2557_4
private theorem n2557_0_0j10 : SpanFeatureComponent (atomOwner ⟨2557,by decide⟩) 124 (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) (⟨3258309,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2557_valid endpointValue2558_valid endpointPass2557_10
theorem atomReplay2557 : Numerics.SpanFeatureBounds (atomOwner ⟨2557,by decide⟩) (atomSpan ⟨2557,by decide⟩) (atomLeft ⟨2557,by decide⟩) (atomRight ⟨2557,by decide⟩) := by
  have hs : atomSpan ⟨2557,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2557,by decide⟩ = (⟨28151382709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2557,by decide⟩ = (⟨3258309,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2557_0_0j0
  · exact n2557_0_0j1
  · exact n2557_0_0j2
  · exact n2557_0_0j3
  · exact n2557_0_0j4
  · exact n2557_0_0j5
  · exact n2557_0_0j6
  · exact n2557_0_0j7
  · exact n2557_0_0j8
  · exact n2557_0_0j9
  · exact n2557_0_0j10
private theorem n2558_0_0j0 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2558_0_0v (by simp) n2558_0_0t0
private theorem n2558_0_0j1 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2558_0_0v (by simp) n2558_0_0t1
private theorem n2558_0_0j2 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2558_0_0v (by simp) n2558_0_0t2
private theorem n2558_0_0j3 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2558_0_0v (by simp) n2558_0_0t3
private theorem n2558_0_0j5 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2558_0_0v (by simp) n2558_0_0t5
private theorem n2558_0_0j6 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2558_0_0v (fun _ => activeSpan124) n2558_0_0t6
private theorem n2558_0_0j7 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2558_0_0v (by simp) n2558_0_0t7
private theorem n2558_0_0j8 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2558_0_0v (by simp) n2558_0_0t8
private theorem n2558_0_0j9 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2558_0_0v (by simp) n2558_0_0t9
private theorem n2558_0_0j4 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2558_valid endpointValue2559_valid endpointPass2558_4
private theorem n2558_0_0j10 : SpanFeatureComponent (atomOwner ⟨2558,by decide⟩) 124 (⟨3258309,5242880,by decide,by decide⟩ : ℚ) (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2558_valid endpointValue2559_valid endpointPass2558_10
theorem atomReplay2558 : Numerics.SpanFeatureBounds (atomOwner ⟨2558,by decide⟩) (atomSpan ⟨2558,by decide⟩) (atomLeft ⟨2558,by decide⟩) (atomRight ⟨2558,by decide⟩) := by
  have hs : atomSpan ⟨2558,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2558,by decide⟩ = (⟨3258309,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2558,by decide⟩ = (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2558_0_0j0
  · exact n2558_0_0j1
  · exact n2558_0_0j2
  · exact n2558_0_0j3
  · exact n2558_0_0j4
  · exact n2558_0_0j5
  · exact n2558_0_0j6
  · exact n2558_0_0j7
  · exact n2558_0_0j8
  · exact n2558_0_0j9
  · exact n2558_0_0j10
private theorem n2559_0_0j0 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2559_0_0v (by simp) n2559_0_0t0
private theorem n2559_0_0j1 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2559_0_0v (by simp) n2559_0_0t1
private theorem n2559_0_0j2 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2559_0_0v (by simp) n2559_0_0t2
private theorem n2559_0_0j3 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2559_0_0v (by simp) n2559_0_0t3
private theorem n2559_0_0j5 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2559_0_0v (by simp) n2559_0_0t5
private theorem n2559_0_0j6 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2559_0_0v (fun _ => activeSpan124) n2559_0_0t6
private theorem n2559_0_0j7 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2559_0_0v (by simp) n2559_0_0t7
private theorem n2559_0_0j8 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2559_0_0v (by simp) n2559_0_0t8
private theorem n2559_0_0j9 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2559_0_0v (by simp) n2559_0_0t9
private theorem n2559_0_0j4 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2559_valid endpointValue2560_valid endpointPass2559_4
private theorem n2559_0_0j10 : SpanFeatureComponent (atomOwner ⟨2559,by decide⟩) 124 (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) (⟨140763029,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2559_valid endpointValue2560_valid endpointPass2559_10
theorem atomReplay2559 : Numerics.SpanFeatureBounds (atomOwner ⟨2559,by decide⟩) (atomSpan ⟨2559,by decide⟩) (atomLeft ⟨2559,by decide⟩) (atomRight ⟨2559,by decide⟩) := by
  have hs : atomSpan ⟨2559,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2559,by decide⟩ = (⟨28152197459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2559,by decide⟩ = (⟨140763029,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2559_0_0j0
  · exact n2559_0_0j1
  · exact n2559_0_0j2
  · exact n2559_0_0j3
  · exact n2559_0_0j4
  · exact n2559_0_0j5
  · exact n2559_0_0j6
  · exact n2559_0_0j7
  · exact n2559_0_0j8
  · exact n2559_0_0j9
  · exact n2559_0_0j10

theorem replayPart79 : CoversIndices AtomReplayed 2528 2560 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2528 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2528
  · intro h
    exact atomReplay2529
  · intro h
    exact atomReplay2530
  · intro h
    exact atomReplay2531
  · intro h
    exact atomReplay2532
  · intro h
    exact atomReplay2533
  · intro h
    exact atomReplay2534
  · intro h
    exact atomReplay2535
  · intro h
    exact atomReplay2536
  · intro h
    exact atomReplay2537
  · intro h
    exact atomReplay2538
  · intro h
    exact atomReplay2539
  · intro h
    exact atomReplay2540
  · intro h
    exact atomReplay2541
  · intro h
    exact atomReplay2542
  · intro h
    exact atomReplay2543
  · intro h
    exact atomReplay2544
  · intro h
    exact atomReplay2545
  · intro h
    exact atomReplay2546
  · intro h
    exact atomReplay2547
  · intro h
    exact atomReplay2548
  · intro h
    exact atomReplay2549
  · intro h
    exact atomReplay2550
  · intro h
    exact atomReplay2551
  · intro h
    exact atomReplay2552
  · intro h
    exact atomReplay2553
  · intro h
    exact atomReplay2554
  · intro h
    exact atomReplay2555
  · intro h
    exact atomReplay2556
  · intro h
    exact atomReplay2557
  · intro h
    exact atomReplay2558
  · intro h
    exact atomReplay2559
end Frankl.CertificateFeature
