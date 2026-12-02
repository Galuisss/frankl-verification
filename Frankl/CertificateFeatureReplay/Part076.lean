import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part076
import Frankl.CertificateFeatureReplay.Part074
import Frankl.CertificateActiveSets.Part030
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2432_0_0j0 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2432_0_0v (by simp) n2432_0_0t0
private theorem n2432_0_0j1 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2432_0_0v (by simp) n2432_0_0t1
private theorem n2432_0_0j2 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2432_0_0v (by simp) n2432_0_0t2
private theorem n2432_0_0j3 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2432_0_0v (by simp) n2432_0_0t3
private theorem n2432_0_0j5 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2432_0_0v (by simp) n2432_0_0t5
private theorem n2432_0_0j6 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2432_0_0v (fun _ => activeSpan123) n2432_0_0t6
private theorem n2432_0_0j7 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2432_0_0v (by simp) n2432_0_0t7
private theorem n2432_0_0j8 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2432_0_0v (by simp) n2432_0_0t8
private theorem n2432_0_0j9 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2432_0_0v (by simp) n2432_0_0t9
private theorem n2432_0_0j4 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2432_valid endpointValue2433_valid endpointPass2432_4
private theorem n2432_0_0j10 : SpanFeatureComponent (atomOwner ⟨2432,by decide⟩) 123 (⟨16248567,26214400,by decide,by decide⟩ : ℚ) (⟨6855029,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2432_valid endpointValue2433_valid endpointPass2432_10
theorem atomReplay2432 : Numerics.SpanFeatureBounds (atomOwner ⟨2432,by decide⟩) (atomSpan ⟨2432,by decide⟩) (atomLeft ⟨2432,by decide⟩) (atomRight ⟨2432,by decide⟩) := by
  have hs : atomSpan ⟨2432,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2432,by decide⟩ = (⟨16248567,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2432,by decide⟩ = (⟨6855029,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2432_0_0j0
  · exact n2432_0_0j1
  · exact n2432_0_0j2
  · exact n2432_0_0j3
  · exact n2432_0_0j4
  · exact n2432_0_0j5
  · exact n2432_0_0j6
  · exact n2432_0_0j7
  · exact n2432_0_0j8
  · exact n2432_0_0j9
  · exact n2432_0_0j10
private theorem n2433_0_0j0 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2433_0_0v (by simp) n2433_0_0t0
private theorem n2433_0_0j1 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2433_0_0v (by simp) n2433_0_0t1
private theorem n2433_0_0j2 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2433_0_0v (by simp) n2433_0_0t2
private theorem n2433_0_0j3 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2433_0_0v (by simp) n2433_0_0t3
private theorem n2433_0_0j5 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2433_0_0v (by simp) n2433_0_0t5
private theorem n2433_0_0j6 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2433_0_0v (fun _ => activeSpan123) n2433_0_0t6
private theorem n2433_0_0j7 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2433_0_0v (by simp) n2433_0_0t7
private theorem n2433_0_0j8 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2433_0_0v (by simp) n2433_0_0t8
private theorem n2433_0_0j9 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2433_0_0v (by simp) n2433_0_0t9
private theorem n2433_0_0j4 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2433_valid endpointValue2434_valid endpointPass2433_4
private theorem n2433_0_0j10 : SpanFeatureComponent (atomOwner ⟨2433,by decide⟩) 123 (⟨6855029,11059200,by decide,by decide⟩ : ℚ) (⟨438731947,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2433_valid endpointValue2434_valid endpointPass2433_10
theorem atomReplay2433 : Numerics.SpanFeatureBounds (atomOwner ⟨2433,by decide⟩) (atomSpan ⟨2433,by decide⟩) (atomLeft ⟨2433,by decide⟩) (atomRight ⟨2433,by decide⟩) := by
  have hs : atomSpan ⟨2433,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2433,by decide⟩ = (⟨6855029,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2433,by decide⟩ = (⟨438731947,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2433_0_0j0
  · exact n2433_0_0j1
  · exact n2433_0_0j2
  · exact n2433_0_0j3
  · exact n2433_0_0j4
  · exact n2433_0_0j5
  · exact n2433_0_0j6
  · exact n2433_0_0j7
  · exact n2433_0_0j8
  · exact n2433_0_0j9
  · exact n2433_0_0j10
private theorem n2434_0_0j0 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2434_0_0v (by simp) n2434_0_0t0
private theorem n2434_0_0j1 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2434_0_0v (by simp) n2434_0_0t1
private theorem n2434_0_0j2 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2434_0_0v (by simp) n2434_0_0t2
private theorem n2434_0_0j3 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2434_0_0v (by simp) n2434_0_0t3
private theorem n2434_0_0j5 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2434_0_0v (by simp) n2434_0_0t5
private theorem n2434_0_0j6 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2434_0_0v (fun _ => activeSpan123) n2434_0_0t6
private theorem n2434_0_0j7 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2434_0_0v (by simp) n2434_0_0t7
private theorem n2434_0_0j8 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2434_0_0v (by simp) n2434_0_0t8
private theorem n2434_0_0j9 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2434_0_0v (by simp) n2434_0_0t9
private theorem n2434_0_0j4 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2434_valid endpointValue2435_valid endpointPass2434_4
private theorem n2434_0_0j10 : SpanFeatureComponent (atomOwner ⟨2434,by decide⟩) 123 (⟨438731947,707788800,by decide,by decide⟩ : ℚ) (⟨2031211,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2434_valid endpointValue2435_valid endpointPass2434_10
theorem atomReplay2434 : Numerics.SpanFeatureBounds (atomOwner ⟨2434,by decide⟩) (atomSpan ⟨2434,by decide⟩) (atomLeft ⟨2434,by decide⟩) (atomRight ⟨2434,by decide⟩) := by
  have hs : atomSpan ⟨2434,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2434,by decide⟩ = (⟨438731947,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2434,by decide⟩ = (⟨2031211,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2434_0_0j0
  · exact n2434_0_0j1
  · exact n2434_0_0j2
  · exact n2434_0_0j3
  · exact n2434_0_0j4
  · exact n2434_0_0j5
  · exact n2434_0_0j6
  · exact n2434_0_0j7
  · exact n2434_0_0j8
  · exact n2434_0_0j9
  · exact n2434_0_0j10
private theorem n2435_0_0j0 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2435_0_0v (by simp) n2435_0_0t0
private theorem n2435_0_0j1 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2435_0_0v (by simp) n2435_0_0t1
private theorem n2435_0_0j2 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2435_0_0v (by simp) n2435_0_0t2
private theorem n2435_0_0j3 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2435_0_0v (by simp) n2435_0_0t3
private theorem n2435_0_0j5 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2435_0_0v (by simp) n2435_0_0t5
private theorem n2435_0_0j6 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2435_0_0v (fun _ => activeSpan123) n2435_0_0t6
private theorem n2435_0_0j7 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2435_0_0v (by simp) n2435_0_0t7
private theorem n2435_0_0j8 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2435_0_0v (by simp) n2435_0_0t8
private theorem n2435_0_0j9 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2435_0_0v (by simp) n2435_0_0t9
private theorem n2435_0_0j4 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2435_valid endpointValue2436_valid endpointPass2435_4
private theorem n2435_0_0j10 : SpanFeatureComponent (atomOwner ⟨2435,by decide⟩) 123 (⟨2031211,3276800,by decide,by decide⟩ : ℚ) (⟨107119,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2435_valid endpointValue2436_valid endpointPass2435_10
theorem atomReplay2435 : Numerics.SpanFeatureBounds (atomOwner ⟨2435,by decide⟩) (atomSpan ⟨2435,by decide⟩) (atomLeft ⟨2435,by decide⟩) (atomRight ⟨2435,by decide⟩) := by
  have hs : atomSpan ⟨2435,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2435,by decide⟩ = (⟨2031211,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2435,by decide⟩ = (⟨107119,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2435_0_0j0
  · exact n2435_0_0j1
  · exact n2435_0_0j2
  · exact n2435_0_0j3
  · exact n2435_0_0j4
  · exact n2435_0_0j5
  · exact n2435_0_0j6
  · exact n2435_0_0j7
  · exact n2435_0_0j8
  · exact n2435_0_0j9
  · exact n2435_0_0j10
private theorem n2436_0_0j0 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2436_0_0v (by simp) n2436_0_0t0
private theorem n2436_0_0j1 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2436_0_0v (by simp) n2436_0_0t1
private theorem n2436_0_0j2 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2436_0_0v (by simp) n2436_0_0t2
private theorem n2436_0_0j3 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2436_0_0v (by simp) n2436_0_0t3
private theorem n2436_0_0j5 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2436_0_0v (by simp) n2436_0_0t5
private theorem n2436_0_0j6 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2436_0_0v (fun _ => activeSpan123) n2436_0_0t6
private theorem n2436_0_0j7 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2436_0_0v (by simp) n2436_0_0t7
private theorem n2436_0_0j8 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2436_0_0v (by simp) n2436_0_0t8
private theorem n2436_0_0j9 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2436_0_0v (by simp) n2436_0_0t9
private theorem n2436_0_0j4 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2436_valid endpointValue2437_valid endpointPass2436_4
private theorem n2436_0_0j10 : SpanFeatureComponent (atomOwner ⟨2436,by decide⟩) 123 (⟨107119,172800,by decide,by decide⟩ : ℚ) (⟨54846919,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2436_valid endpointValue2437_valid endpointPass2436_10
theorem atomReplay2436 : Numerics.SpanFeatureBounds (atomOwner ⟨2436,by decide⟩) (atomSpan ⟨2436,by decide⟩) (atomLeft ⟨2436,by decide⟩) (atomRight ⟨2436,by decide⟩) := by
  have hs : atomSpan ⟨2436,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2436,by decide⟩ = (⟨107119,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2436,by decide⟩ = (⟨54846919,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2436_0_0j0
  · exact n2436_0_0j1
  · exact n2436_0_0j2
  · exact n2436_0_0j3
  · exact n2436_0_0j4
  · exact n2436_0_0j5
  · exact n2436_0_0j6
  · exact n2436_0_0j7
  · exact n2436_0_0j8
  · exact n2436_0_0j9
  · exact n2436_0_0j10
private theorem n2437_0_0j0 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2437_0_0v (by simp) n2437_0_0t0
private theorem n2437_0_0j1 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2437_0_0v (by simp) n2437_0_0t1
private theorem n2437_0_0j2 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2437_0_0v (by simp) n2437_0_0t2
private theorem n2437_0_0j3 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2437_0_0v (by simp) n2437_0_0t3
private theorem n2437_0_0j5 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2437_0_0v (by simp) n2437_0_0t5
private theorem n2437_0_0j6 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2437_0_0v (fun _ => activeSpan123) n2437_0_0t6
private theorem n2437_0_0j7 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2437_0_0v (by simp) n2437_0_0t7
private theorem n2437_0_0j8 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2437_0_0v (by simp) n2437_0_0t8
private theorem n2437_0_0j9 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2437_0_0v (by simp) n2437_0_0t9
private theorem n2437_0_0j4 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2437_valid endpointValue2438_valid endpointPass2437_4
private theorem n2437_0_0j10 : SpanFeatureComponent (atomOwner ⟨2437,by decide⟩) 123 (⟨54846919,88473600,by decide,by decide⟩ : ℚ) (⟨253929,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2437_valid endpointValue2438_valid endpointPass2437_10
theorem atomReplay2437 : Numerics.SpanFeatureBounds (atomOwner ⟨2437,by decide⟩) (atomSpan ⟨2437,by decide⟩) (atomLeft ⟨2437,by decide⟩) (atomRight ⟨2437,by decide⟩) := by
  have hs : atomSpan ⟨2437,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2437,by decide⟩ = (⟨54846919,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2437,by decide⟩ = (⟨253929,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2437_0_0j0
  · exact n2437_0_0j1
  · exact n2437_0_0j2
  · exact n2437_0_0j3
  · exact n2437_0_0j4
  · exact n2437_0_0j5
  · exact n2437_0_0j6
  · exact n2437_0_0j7
  · exact n2437_0_0j8
  · exact n2437_0_0j9
  · exact n2437_0_0j10
private theorem n2438_0_0j0 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2438_0_0v (by simp) n2438_0_0t0
private theorem n2438_0_0j1 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2438_0_0v (by simp) n2438_0_0t1
private theorem n2438_0_0j2 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2438_0_0v (by simp) n2438_0_0t2
private theorem n2438_0_0j3 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2438_0_0v (by simp) n2438_0_0t3
private theorem n2438_0_0j5 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2438_0_0v (by simp) n2438_0_0t5
private theorem n2438_0_0j6 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2438_0_0v (fun _ => activeSpan123) n2438_0_0t6
private theorem n2438_0_0j7 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2438_0_0v (by simp) n2438_0_0t7
private theorem n2438_0_0j8 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2438_0_0v (by simp) n2438_0_0t8
private theorem n2438_0_0j9 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2438_0_0v (by simp) n2438_0_0t9
private theorem n2438_0_0j4 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2438_valid endpointValue2439_valid endpointPass2438_4
private theorem n2438_0_0j10 : SpanFeatureComponent (atomOwner ⟨2438,by decide⟩) 123 (⟨253929,409600,by decide,by decide⟩ : ℚ) (⟨54850157,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2438_valid endpointValue2439_valid endpointPass2438_10
theorem atomReplay2438 : Numerics.SpanFeatureBounds (atomOwner ⟨2438,by decide⟩) (atomSpan ⟨2438,by decide⟩) (atomLeft ⟨2438,by decide⟩) (atomRight ⟨2438,by decide⟩) := by
  have hs : atomSpan ⟨2438,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2438,by decide⟩ = (⟨253929,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2438,by decide⟩ = (⟨54850157,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2438_0_0j0
  · exact n2438_0_0j1
  · exact n2438_0_0j2
  · exact n2438_0_0j3
  · exact n2438_0_0j4
  · exact n2438_0_0j5
  · exact n2438_0_0j6
  · exact n2438_0_0j7
  · exact n2438_0_0j8
  · exact n2438_0_0j9
  · exact n2438_0_0j10
private theorem n2439_0_0j0 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2439_0_0v (by simp) n2439_0_0t0
private theorem n2439_0_0j1 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2439_0_0v (by simp) n2439_0_0t1
private theorem n2439_0_0j2 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2439_0_0v (by simp) n2439_0_0t2
private theorem n2439_0_0j3 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2439_0_0v (by simp) n2439_0_0t3
private theorem n2439_0_0j5 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2439_0_0v (by simp) n2439_0_0t5
private theorem n2439_0_0j6 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2439_0_0v (fun _ => activeSpan123) n2439_0_0t6
private theorem n2439_0_0j7 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2439_0_0v (by simp) n2439_0_0t7
private theorem n2439_0_0j8 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2439_0_0v (by simp) n2439_0_0t8
private theorem n2439_0_0j9 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2439_0_0v (by simp) n2439_0_0t9
private theorem n2439_0_0j4 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2439_valid endpointValue2440_valid endpointPass2439_4
private theorem n2439_0_0j10 : SpanFeatureComponent (atomOwner ⟨2439,by decide⟩) 123 (⟨54850157,88473600,by decide,by decide⟩ : ℚ) (⟨857053,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2439_valid endpointValue2440_valid endpointPass2439_10
theorem atomReplay2439 : Numerics.SpanFeatureBounds (atomOwner ⟨2439,by decide⟩) (atomSpan ⟨2439,by decide⟩) (atomLeft ⟨2439,by decide⟩) (atomRight ⟨2439,by decide⟩) := by
  have hs : atomSpan ⟨2439,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2439,by decide⟩ = (⟨54850157,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2439,by decide⟩ = (⟨857053,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2439_0_0j0
  · exact n2439_0_0j1
  · exact n2439_0_0j2
  · exact n2439_0_0j3
  · exact n2439_0_0j4
  · exact n2439_0_0j5
  · exact n2439_0_0j6
  · exact n2439_0_0j7
  · exact n2439_0_0j8
  · exact n2439_0_0j9
  · exact n2439_0_0j10
private theorem n2440_0_0j0 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2440_0_0v (by simp) n2440_0_0t0
private theorem n2440_0_0j1 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2440_0_0v (by simp) n2440_0_0t1
private theorem n2440_0_0j2 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2440_0_0v (by simp) n2440_0_0t2
private theorem n2440_0_0j3 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2440_0_0v (by simp) n2440_0_0t3
private theorem n2440_0_0j5 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2440_0_0v (by simp) n2440_0_0t5
private theorem n2440_0_0j6 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2440_0_0v (fun _ => activeSpan123) n2440_0_0t6
private theorem n2440_0_0j7 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2440_0_0v (by simp) n2440_0_0t7
private theorem n2440_0_0j8 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2440_0_0v (by simp) n2440_0_0t8
private theorem n2440_0_0j9 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2440_0_0v (by simp) n2440_0_0t9
private theorem n2440_0_0j4 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2440_valid endpointValue2441_valid endpointPass2440_4
private theorem n2440_0_0j10 : SpanFeatureComponent (atomOwner ⟨2440,by decide⟩) 123 (⟨857053,1382400,by decide,by decide⟩ : ℚ) (⟨31,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2440_valid endpointValue2441_valid endpointPass2440_10
theorem atomReplay2440 : Numerics.SpanFeatureBounds (atomOwner ⟨2440,by decide⟩) (atomSpan ⟨2440,by decide⟩) (atomLeft ⟨2440,by decide⟩) (atomRight ⟨2440,by decide⟩) := by
  have hs : atomSpan ⟨2440,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2440,by decide⟩ = (⟨857053,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2440,by decide⟩ = (⟨31,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2440_0_0j0
  · exact n2440_0_0j1
  · exact n2440_0_0j2
  · exact n2440_0_0j3
  · exact n2440_0_0j4
  · exact n2440_0_0j5
  · exact n2440_0_0j6
  · exact n2440_0_0j7
  · exact n2440_0_0j8
  · exact n2440_0_0j9
  · exact n2440_0_0j10
private theorem n2441_0_0j0 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2441_0_0v (by simp) n2441_0_0t0
private theorem n2441_0_0j1 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2441_0_0v (by simp) n2441_0_0t1
private theorem n2441_0_0j2 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2441_0_0v (by simp) n2441_0_0t2
private theorem n2441_0_0j3 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2441_0_0v (by simp) n2441_0_0t3
private theorem n2441_0_0j5 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2441_0_0v (by simp) n2441_0_0t5
private theorem n2441_0_0j6 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2441_0_0v (fun _ => activeSpan124) n2441_0_0t6
private theorem n2441_0_0j7 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2441_0_0v (by simp) n2441_0_0t7
private theorem n2441_0_0j8 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2441_0_0v (by simp) n2441_0_0t8
private theorem n2441_0_0j9 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2441_0_0v (by simp) n2441_0_0t9
private theorem n2441_0_0j4 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2441_valid endpointValue2442_valid endpointPass2441_4
private theorem n2441_0_0j10 : SpanFeatureComponent (atomOwner ⟨2441,by decide⟩) 124 (⟨31,50,by decide,by decide⟩ : ℚ) (⟨857123,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2441_valid endpointValue2442_valid endpointPass2441_10
theorem atomReplay2441 : Numerics.SpanFeatureBounds (atomOwner ⟨2441,by decide⟩) (atomSpan ⟨2441,by decide⟩) (atomLeft ⟨2441,by decide⟩) (atomRight ⟨2441,by decide⟩) := by
  have hs : atomSpan ⟨2441,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2441,by decide⟩ = (⟨31,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2441,by decide⟩ = (⟨857123,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2441_0_0j0
  · exact n2441_0_0j1
  · exact n2441_0_0j2
  · exact n2441_0_0j3
  · exact n2441_0_0j4
  · exact n2441_0_0j5
  · exact n2441_0_0j6
  · exact n2441_0_0j7
  · exact n2441_0_0j8
  · exact n2441_0_0j9
  · exact n2441_0_0j10
private theorem n2442_0_0j0 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2442_0_0v (by simp) n2442_0_0t0
private theorem n2442_0_0j1 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2442_0_0v (by simp) n2442_0_0t1
private theorem n2442_0_0j2 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2442_0_0v (by simp) n2442_0_0t2
private theorem n2442_0_0j3 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2442_0_0v (by simp) n2442_0_0t3
private theorem n2442_0_0j5 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2442_0_0v (by simp) n2442_0_0t5
private theorem n2442_0_0j6 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2442_0_0v (fun _ => activeSpan124) n2442_0_0t6
private theorem n2442_0_0j7 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2442_0_0v (by simp) n2442_0_0t7
private theorem n2442_0_0j8 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2442_0_0v (by simp) n2442_0_0t8
private theorem n2442_0_0j9 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2442_0_0v (by simp) n2442_0_0t9
private theorem n2442_0_0j4 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2442_valid endpointValue2443_valid endpointPass2442_4
private theorem n2442_0_0j10 : SpanFeatureComponent (atomOwner ⟨2442,by decide⟩) 124 (⟨857123,1382400,by decide,by decide⟩ : ℚ) (⟨54857107,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2442_valid endpointValue2443_valid endpointPass2442_10
theorem atomReplay2442 : Numerics.SpanFeatureBounds (atomOwner ⟨2442,by decide⟩) (atomSpan ⟨2442,by decide⟩) (atomLeft ⟨2442,by decide⟩) (atomRight ⟨2442,by decide⟩) := by
  have hs : atomSpan ⟨2442,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2442,by decide⟩ = (⟨857123,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2442,by decide⟩ = (⟨54857107,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2442_0_0j0
  · exact n2442_0_0j1
  · exact n2442_0_0j2
  · exact n2442_0_0j3
  · exact n2442_0_0j4
  · exact n2442_0_0j5
  · exact n2442_0_0j6
  · exact n2442_0_0j7
  · exact n2442_0_0j8
  · exact n2442_0_0j9
  · exact n2442_0_0j10
private theorem n2443_0_0j0 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2443_0_0v (by simp) n2443_0_0t0
private theorem n2443_0_0j1 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2443_0_0v (by simp) n2443_0_0t1
private theorem n2443_0_0j2 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2443_0_0v (by simp) n2443_0_0t2
private theorem n2443_0_0j3 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2443_0_0v (by simp) n2443_0_0t3
private theorem n2443_0_0j5 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2443_0_0v (by simp) n2443_0_0t5
private theorem n2443_0_0j6 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2443_0_0v (fun _ => activeSpan124) n2443_0_0t6
private theorem n2443_0_0j7 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2443_0_0v (by simp) n2443_0_0t7
private theorem n2443_0_0j8 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2443_0_0v (by simp) n2443_0_0t8
private theorem n2443_0_0j9 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2443_0_0v (by simp) n2443_0_0t9
private theorem n2443_0_0j4 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2443_valid endpointValue2444_valid endpointPass2443_4
private theorem n2443_0_0j10 : SpanFeatureComponent (atomOwner ⟨2443,by decide⟩) 124 (⟨54857107,88473600,by decide,by decide⟩ : ℚ) (⟨10159,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2443_valid endpointValue2444_valid endpointPass2443_10
theorem atomReplay2443 : Numerics.SpanFeatureBounds (atomOwner ⟨2443,by decide⟩) (atomSpan ⟨2443,by decide⟩) (atomLeft ⟨2443,by decide⟩) (atomRight ⟨2443,by decide⟩) := by
  have hs : atomSpan ⟨2443,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2443,by decide⟩ = (⟨54857107,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2443,by decide⟩ = (⟨10159,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2443_0_0j0
  · exact n2443_0_0j1
  · exact n2443_0_0j2
  · exact n2443_0_0j3
  · exact n2443_0_0j4
  · exact n2443_0_0j5
  · exact n2443_0_0j6
  · exact n2443_0_0j7
  · exact n2443_0_0j8
  · exact n2443_0_0j9
  · exact n2443_0_0j10
private theorem n2444_0_0j0 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2444_0_0v (by simp) n2444_0_0t0
private theorem n2444_0_0j1 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2444_0_0v (by simp) n2444_0_0t1
private theorem n2444_0_0j2 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2444_0_0v (by simp) n2444_0_0t2
private theorem n2444_0_0j3 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2444_0_0v (by simp) n2444_0_0t3
private theorem n2444_0_0j5 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2444_0_0v (by simp) n2444_0_0t5
private theorem n2444_0_0j6 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2444_0_0v (fun _ => activeSpan124) n2444_0_0t6
private theorem n2444_0_0j7 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2444_0_0v (by simp) n2444_0_0t7
private theorem n2444_0_0j8 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2444_0_0v (by simp) n2444_0_0t8
private theorem n2444_0_0j9 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2444_0_0v (by simp) n2444_0_0t9
private theorem n2444_0_0j4 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2444_valid endpointValue2445_valid endpointPass2444_4
private theorem n2444_0_0j10 : SpanFeatureComponent (atomOwner ⟨2444,by decide⟩) 124 (⟨10159,16384,by decide,by decide⟩ : ℚ) (⟨10972069,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2444_valid endpointValue2445_valid endpointPass2444_10
theorem atomReplay2444 : Numerics.SpanFeatureBounds (atomOwner ⟨2444,by decide⟩) (atomSpan ⟨2444,by decide⟩) (atomLeft ⟨2444,by decide⟩) (atomRight ⟨2444,by decide⟩) := by
  have hs : atomSpan ⟨2444,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2444,by decide⟩ = (⟨10159,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2444,by decide⟩ = (⟨10972069,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2444_0_0j0
  · exact n2444_0_0j1
  · exact n2444_0_0j2
  · exact n2444_0_0j3
  · exact n2444_0_0j4
  · exact n2444_0_0j5
  · exact n2444_0_0j6
  · exact n2444_0_0j7
  · exact n2444_0_0j8
  · exact n2444_0_0j9
  · exact n2444_0_0j10
private theorem n2445_0_0j0 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2445_0_0v (by simp) n2445_0_0t0
private theorem n2445_0_0j1 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2445_0_0v (by simp) n2445_0_0t1
private theorem n2445_0_0j2 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2445_0_0v (by simp) n2445_0_0t2
private theorem n2445_0_0j3 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2445_0_0v (by simp) n2445_0_0t3
private theorem n2445_0_0j5 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2445_0_0v (by simp) n2445_0_0t5
private theorem n2445_0_0j6 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2445_0_0v (fun _ => activeSpan124) n2445_0_0t6
private theorem n2445_0_0j7 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2445_0_0v (by simp) n2445_0_0t7
private theorem n2445_0_0j8 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2445_0_0v (by simp) n2445_0_0t8
private theorem n2445_0_0j9 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2445_0_0v (by simp) n2445_0_0t9
private theorem n2445_0_0j4 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2445_valid endpointValue2446_valid endpointPass2445_4
private theorem n2445_0_0j10 : SpanFeatureComponent (atomOwner ⟨2445,by decide⟩) 124 (⟨10972069,17694720,by decide,by decide⟩ : ℚ) (⟨107153,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2445_valid endpointValue2446_valid endpointPass2445_10
theorem atomReplay2445 : Numerics.SpanFeatureBounds (atomOwner ⟨2445,by decide⟩) (atomSpan ⟨2445,by decide⟩) (atomLeft ⟨2445,by decide⟩) (atomRight ⟨2445,by decide⟩) := by
  have hs : atomSpan ⟨2445,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2445,by decide⟩ = (⟨10972069,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2445,by decide⟩ = (⟨107153,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2445_0_0j0
  · exact n2445_0_0j1
  · exact n2445_0_0j2
  · exact n2445_0_0j3
  · exact n2445_0_0j4
  · exact n2445_0_0j5
  · exact n2445_0_0j6
  · exact n2445_0_0j7
  · exact n2445_0_0j8
  · exact n2445_0_0j9
  · exact n2445_0_0j10
private theorem n2446_0_0j0 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2446_0_0v (by simp) n2446_0_0t0
private theorem n2446_0_0j1 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2446_0_0v (by simp) n2446_0_0t1
private theorem n2446_0_0j2 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2446_0_0v (by simp) n2446_0_0t2
private theorem n2446_0_0j3 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2446_0_0v (by simp) n2446_0_0t3
private theorem n2446_0_0j5 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2446_0_0v (by simp) n2446_0_0t5
private theorem n2446_0_0j6 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2446_0_0v (fun _ => activeSpan124) n2446_0_0t6
private theorem n2446_0_0j7 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2446_0_0v (by simp) n2446_0_0t7
private theorem n2446_0_0j8 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2446_0_0v (by simp) n2446_0_0t8
private theorem n2446_0_0j9 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2446_0_0v (by simp) n2446_0_0t9
private theorem n2446_0_0j4 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2446_valid endpointValue2447_valid endpointPass2446_4
private theorem n2446_0_0j10 : SpanFeatureComponent (atomOwner ⟨2446,by decide⟩) 124 (⟨107153,172800,by decide,by decide⟩ : ℚ) (⟨2032021,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2446_valid endpointValue2447_valid endpointPass2446_10
theorem atomReplay2446 : Numerics.SpanFeatureBounds (atomOwner ⟨2446,by decide⟩) (atomSpan ⟨2446,by decide⟩) (atomLeft ⟨2446,by decide⟩) (atomRight ⟨2446,by decide⟩) := by
  have hs : atomSpan ⟨2446,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2446,by decide⟩ = (⟨107153,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2446,by decide⟩ = (⟨2032021,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2446_0_0j0
  · exact n2446_0_0j1
  · exact n2446_0_0j2
  · exact n2446_0_0j3
  · exact n2446_0_0j4
  · exact n2446_0_0j5
  · exact n2446_0_0j6
  · exact n2446_0_0j7
  · exact n2446_0_0j8
  · exact n2446_0_0j9
  · exact n2446_0_0j10
private theorem n2447_0_0j0 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2447_0_0v (by simp) n2447_0_0t0
private theorem n2447_0_0j1 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2447_0_0v (by simp) n2447_0_0t1
private theorem n2447_0_0j2 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2447_0_0v (by simp) n2447_0_0t2
private theorem n2447_0_0j3 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2447_0_0v (by simp) n2447_0_0t3
private theorem n2447_0_0j5 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2447_0_0v (by simp) n2447_0_0t5
private theorem n2447_0_0j6 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2447_0_0v (fun _ => activeSpan124) n2447_0_0t6
private theorem n2447_0_0j7 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2447_0_0v (by simp) n2447_0_0t7
private theorem n2447_0_0j8 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2447_0_0v (by simp) n2447_0_0t8
private theorem n2447_0_0j9 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2447_0_0v (by simp) n2447_0_0t9
private theorem n2447_0_0j4 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2447_valid endpointValue2448_valid endpointPass2447_4
private theorem n2447_0_0j10 : SpanFeatureComponent (atomOwner ⟨2447,by decide⟩) 124 (⟨2032021,3276800,by decide,by decide⟩ : ℚ) (⟨87785233,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2447_valid endpointValue2448_valid endpointPass2447_10
theorem atomReplay2447 : Numerics.SpanFeatureBounds (atomOwner ⟨2447,by decide⟩) (atomSpan ⟨2447,by decide⟩) (atomLeft ⟨2447,by decide⟩) (atomRight ⟨2447,by decide⟩) := by
  have hs : atomSpan ⟨2447,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2447,by decide⟩ = (⟨2032021,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2447,by decide⟩ = (⟨87785233,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2447_0_0j0
  · exact n2447_0_0j1
  · exact n2447_0_0j2
  · exact n2447_0_0j3
  · exact n2447_0_0j4
  · exact n2447_0_0j5
  · exact n2447_0_0j6
  · exact n2447_0_0j7
  · exact n2447_0_0j8
  · exact n2447_0_0j9
  · exact n2447_0_0j10
private theorem n2448_0_0j0 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2448_0_0v (by simp) n2448_0_0t0
private theorem n2448_0_0j1 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2448_0_0v (by simp) n2448_0_0t1
private theorem n2448_0_0j2 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2448_0_0v (by simp) n2448_0_0t2
private theorem n2448_0_0j3 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2448_0_0v (by simp) n2448_0_0t3
private theorem n2448_0_0j5 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2448_0_0v (by simp) n2448_0_0t5
private theorem n2448_0_0j6 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2448_0_0v (fun _ => activeSpan124) n2448_0_0t6
private theorem n2448_0_0j7 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2448_0_0v (by simp) n2448_0_0t7
private theorem n2448_0_0j8 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2448_0_0v (by simp) n2448_0_0t8
private theorem n2448_0_0j9 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2448_0_0v (by simp) n2448_0_0t9
private theorem n2448_0_0j4 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2448_valid endpointValue2449_valid endpointPass2448_4
private theorem n2448_0_0j10 : SpanFeatureComponent (atomOwner ⟨2448,by decide⟩) 124 (⟨87785233,141557760,by decide,by decide⟩ : ℚ) (⟨6858379,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2448_valid endpointValue2449_valid endpointPass2448_10
theorem atomReplay2448 : Numerics.SpanFeatureBounds (atomOwner ⟨2448,by decide⟩) (atomSpan ⟨2448,by decide⟩) (atomLeft ⟨2448,by decide⟩) (atomRight ⟨2448,by decide⟩) := by
  have hs : atomSpan ⟨2448,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2448,by decide⟩ = (⟨87785233,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2448,by decide⟩ = (⟨6858379,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2448_0_0j0
  · exact n2448_0_0j1
  · exact n2448_0_0j2
  · exact n2448_0_0j3
  · exact n2448_0_0j4
  · exact n2448_0_0j5
  · exact n2448_0_0j6
  · exact n2448_0_0j7
  · exact n2448_0_0j8
  · exact n2448_0_0j9
  · exact n2448_0_0j10
private theorem n2449_0_0j0 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2449_0_0v (by simp) n2449_0_0t0
private theorem n2449_0_0j1 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2449_0_0v (by simp) n2449_0_0t1
private theorem n2449_0_0j2 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2449_0_0v (by simp) n2449_0_0t2
private theorem n2449_0_0j3 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2449_0_0v (by simp) n2449_0_0t3
private theorem n2449_0_0j5 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2449_0_0v (by simp) n2449_0_0t5
private theorem n2449_0_0j6 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2449_0_0v (fun _ => activeSpan124) n2449_0_0t6
private theorem n2449_0_0j7 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2449_0_0v (by simp) n2449_0_0t7
private theorem n2449_0_0j8 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2449_0_0v (by simp) n2449_0_0t8
private theorem n2449_0_0j9 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2449_0_0v (by simp) n2449_0_0t9
private theorem n2449_0_0j4 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2449_valid endpointValue2450_valid endpointPass2449_4
private theorem n2449_0_0j10 : SpanFeatureComponent (atomOwner ⟨2449,by decide⟩) 124 (⟨6858379,11059200,by decide,by decide⟩ : ℚ) (⟨16257289,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2449_valid endpointValue2450_valid endpointPass2449_10
theorem atomReplay2449 : Numerics.SpanFeatureBounds (atomOwner ⟨2449,by decide⟩) (atomSpan ⟨2449,by decide⟩) (atomLeft ⟨2449,by decide⟩) (atomRight ⟨2449,by decide⟩) := by
  have hs : atomSpan ⟨2449,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2449,by decide⟩ = (⟨6858379,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2449,by decide⟩ = (⟨16257289,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2449_0_0j0
  · exact n2449_0_0j1
  · exact n2449_0_0j2
  · exact n2449_0_0j3
  · exact n2449_0_0j4
  · exact n2449_0_0j5
  · exact n2449_0_0j6
  · exact n2449_0_0j7
  · exact n2449_0_0j8
  · exact n2449_0_0j9
  · exact n2449_0_0j10
private theorem n2450_0_0j0 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2450_0_0v (by simp) n2450_0_0t0
private theorem n2450_0_0j1 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2450_0_0v (by simp) n2450_0_0t1
private theorem n2450_0_0j2 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2450_0_0v (by simp) n2450_0_0t2
private theorem n2450_0_0j3 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2450_0_0v (by simp) n2450_0_0t3
private theorem n2450_0_0j5 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2450_0_0v (by simp) n2450_0_0t5
private theorem n2450_0_0j6 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2450_0_0v (fun _ => activeSpan124) n2450_0_0t6
private theorem n2450_0_0j7 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2450_0_0v (by simp) n2450_0_0t7
private theorem n2450_0_0j8 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2450_0_0v (by simp) n2450_0_0t8
private theorem n2450_0_0j9 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2450_0_0v (by simp) n2450_0_0t9
private theorem n2450_0_0j4 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2450_valid endpointValue2451_valid endpointPass2450_4
private theorem n2450_0_0j10 : SpanFeatureComponent (atomOwner ⟨2450,by decide⟩) 124 (⟨16257289,26214400,by decide,by decide⟩ : ℚ) (⟨2194789,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2450_valid endpointValue2451_valid endpointPass2450_10
theorem atomReplay2450 : Numerics.SpanFeatureBounds (atomOwner ⟨2450,by decide⟩) (atomSpan ⟨2450,by decide⟩) (atomLeft ⟨2450,by decide⟩) (atomRight ⟨2450,by decide⟩) := by
  have hs : atomSpan ⟨2450,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2450,by decide⟩ = (⟨16257289,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2450,by decide⟩ = (⟨2194789,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2450_0_0j0
  · exact n2450_0_0j1
  · exact n2450_0_0j2
  · exact n2450_0_0j3
  · exact n2450_0_0j4
  · exact n2450_0_0j5
  · exact n2450_0_0j6
  · exact n2450_0_0j7
  · exact n2450_0_0j8
  · exact n2450_0_0j9
  · exact n2450_0_0j10
private theorem n2451_0_0j0 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2451_0_0v (by simp) n2451_0_0t0
private theorem n2451_0_0j1 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2451_0_0v (by simp) n2451_0_0t1
private theorem n2451_0_0j2 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2451_0_0v (by simp) n2451_0_0t2
private theorem n2451_0_0j3 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2451_0_0v (by simp) n2451_0_0t3
private theorem n2451_0_0j5 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2451_0_0v (by simp) n2451_0_0t5
private theorem n2451_0_0j6 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2451_0_0v (fun _ => activeSpan124) n2451_0_0t6
private theorem n2451_0_0j7 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2451_0_0v (by simp) n2451_0_0t7
private theorem n2451_0_0j8 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2451_0_0v (by simp) n2451_0_0t8
private theorem n2451_0_0j9 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2451_0_0v (by simp) n2451_0_0t9
private theorem n2451_0_0j4 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2451_valid endpointValue2452_valid endpointPass2451_4
private theorem n2451_0_0j10 : SpanFeatureComponent (atomOwner ⟨2451,by decide⟩) 124 (⟨2194789,3538944,by decide,by decide⟩ : ℚ) (⟨438969241,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2451_valid endpointValue2452_valid endpointPass2451_10
theorem atomReplay2451 : Numerics.SpanFeatureBounds (atomOwner ⟨2451,by decide⟩) (atomSpan ⟨2451,by decide⟩) (atomLeft ⟨2451,by decide⟩) (atomRight ⟨2451,by decide⟩) := by
  have hs : atomSpan ⟨2451,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2451,by decide⟩ = (⟨2194789,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2451,by decide⟩ = (⟨438969241,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2451_0_0j0
  · exact n2451_0_0j1
  · exact n2451_0_0j2
  · exact n2451_0_0j3
  · exact n2451_0_0j4
  · exact n2451_0_0j5
  · exact n2451_0_0j6
  · exact n2451_0_0j7
  · exact n2451_0_0j8
  · exact n2451_0_0j9
  · exact n2451_0_0j10
private theorem n2452_0_0j0 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2452_0_0v (by simp) n2452_0_0t0
private theorem n2452_0_0j1 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2452_0_0v (by simp) n2452_0_0t1
private theorem n2452_0_0j2 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2452_0_0v (by simp) n2452_0_0t2
private theorem n2452_0_0j3 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2452_0_0v (by simp) n2452_0_0t3
private theorem n2452_0_0j5 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2452_0_0v (by simp) n2452_0_0t5
private theorem n2452_0_0j6 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2452_0_0v (fun _ => activeSpan124) n2452_0_0t6
private theorem n2452_0_0j7 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2452_0_0v (by simp) n2452_0_0t7
private theorem n2452_0_0j8 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2452_0_0v (by simp) n2452_0_0t8
private theorem n2452_0_0j9 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2452_0_0v (by simp) n2452_0_0t9
private theorem n2452_0_0j4 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2452_valid endpointValue2453_valid endpointPass2452_4
private theorem n2452_0_0j10 : SpanFeatureComponent (atomOwner ⟨2452,by decide⟩) 124 (⟨438969241,707788800,by decide,by decide⟩ : ℚ) (⟨6351,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2452_valid endpointValue2453_valid endpointPass2452_10
theorem atomReplay2452 : Numerics.SpanFeatureBounds (atomOwner ⟨2452,by decide⟩) (atomSpan ⟨2452,by decide⟩) (atomLeft ⟨2452,by decide⟩) (atomRight ⟨2452,by decide⟩) := by
  have hs : atomSpan ⟨2452,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2452,by decide⟩ = (⟨438969241,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2452,by decide⟩ = (⟨6351,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2452_0_0j0
  · exact n2452_0_0j1
  · exact n2452_0_0j2
  · exact n2452_0_0j3
  · exact n2452_0_0j4
  · exact n2452_0_0j5
  · exact n2452_0_0j6
  · exact n2452_0_0j7
  · exact n2452_0_0j8
  · exact n2452_0_0j9
  · exact n2452_0_0j10
private theorem n2453_0_0j0 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2453_0_0v (by simp) n2453_0_0t0
private theorem n2453_0_0j1 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2453_0_0v (by simp) n2453_0_0t1
private theorem n2453_0_0j2 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2453_0_0v (by simp) n2453_0_0t2
private theorem n2453_0_0j3 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2453_0_0v (by simp) n2453_0_0t3
private theorem n2453_0_0j5 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2453_0_0v (by simp) n2453_0_0t5
private theorem n2453_0_0j6 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2453_0_0v (fun _ => activeSpan124) n2453_0_0t6
private theorem n2453_0_0j7 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2453_0_0v (by simp) n2453_0_0t7
private theorem n2453_0_0j8 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2453_0_0v (by simp) n2453_0_0t8
private theorem n2453_0_0j9 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2453_0_0v (by simp) n2453_0_0t9
private theorem n2453_0_0j4 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2453_valid endpointValue2454_valid endpointPass2453_4
private theorem n2453_0_0j10 : SpanFeatureComponent (atomOwner ⟨2453,by decide⟩) 124 (⟨6351,10240,by decide,by decide⟩ : ℚ) (⟨438993431,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2453_valid endpointValue2454_valid endpointPass2453_10
theorem atomReplay2453 : Numerics.SpanFeatureBounds (atomOwner ⟨2453,by decide⟩) (atomSpan ⟨2453,by decide⟩) (atomLeft ⟨2453,by decide⟩) (atomRight ⟨2453,by decide⟩) := by
  have hs : atomSpan ⟨2453,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2453,by decide⟩ = (⟨6351,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2453,by decide⟩ = (⟨438993431,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2453_0_0j0
  · exact n2453_0_0j1
  · exact n2453_0_0j2
  · exact n2453_0_0j3
  · exact n2453_0_0j4
  · exact n2453_0_0j5
  · exact n2453_0_0j6
  · exact n2453_0_0j7
  · exact n2453_0_0j8
  · exact n2453_0_0j9
  · exact n2453_0_0j10
private theorem n2454_0_0j0 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2454_0_0v (by simp) n2454_0_0t0
private theorem n2454_0_0j1 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2454_0_0v (by simp) n2454_0_0t1
private theorem n2454_0_0j2 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2454_0_0v (by simp) n2454_0_0t2
private theorem n2454_0_0j3 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2454_0_0v (by simp) n2454_0_0t3
private theorem n2454_0_0j5 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2454_0_0v (by simp) n2454_0_0t5
private theorem n2454_0_0j6 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2454_0_0v (fun _ => activeSpan124) n2454_0_0t6
private theorem n2454_0_0j7 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2454_0_0v (by simp) n2454_0_0t7
private theorem n2454_0_0j8 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2454_0_0v (by simp) n2454_0_0t8
private theorem n2454_0_0j9 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2454_0_0v (by simp) n2454_0_0t9
private theorem n2454_0_0j4 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2454_valid endpointValue2455_valid endpointPass2454_4
private theorem n2454_0_0j10 : SpanFeatureComponent (atomOwner ⟨2454,by decide⟩) 124 (⟨438993431,707788800,by decide,by decide⟩ : ℚ) (⟨54875771,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2454_valid endpointValue2455_valid endpointPass2454_10
theorem atomReplay2454 : Numerics.SpanFeatureBounds (atomOwner ⟨2454,by decide⟩) (atomSpan ⟨2454,by decide⟩) (atomLeft ⟨2454,by decide⟩) (atomRight ⟨2454,by decide⟩) := by
  have hs : atomSpan ⟨2454,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2454,by decide⟩ = (⟨438993431,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2454,by decide⟩ = (⟨54875771,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2454_0_0j0
  · exact n2454_0_0j1
  · exact n2454_0_0j2
  · exact n2454_0_0j3
  · exact n2454_0_0j4
  · exact n2454_0_0j5
  · exact n2454_0_0j6
  · exact n2454_0_0j7
  · exact n2454_0_0j8
  · exact n2454_0_0j9
  · exact n2454_0_0j10
private theorem n2455_0_0j0 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2455_0_0v (by simp) n2455_0_0t0
private theorem n2455_0_0j1 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2455_0_0v (by simp) n2455_0_0t1
private theorem n2455_0_0j2 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2455_0_0v (by simp) n2455_0_0t2
private theorem n2455_0_0j3 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2455_0_0v (by simp) n2455_0_0t3
private theorem n2455_0_0j5 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2455_0_0v (by simp) n2455_0_0t5
private theorem n2455_0_0j6 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2455_0_0v (fun _ => activeSpan124) n2455_0_0t6
private theorem n2455_0_0j7 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2455_0_0v (by simp) n2455_0_0t7
private theorem n2455_0_0j8 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2455_0_0v (by simp) n2455_0_0t8
private theorem n2455_0_0j9 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2455_0_0v (by simp) n2455_0_0t9
private theorem n2455_0_0j4 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2455_valid endpointValue2456_valid endpointPass2455_4
private theorem n2455_0_0j10 : SpanFeatureComponent (atomOwner ⟨2455,by decide⟩) 124 (⟨54875771,88473600,by decide,by decide⟩ : ℚ) (⟨650399,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2455_valid endpointValue2456_valid endpointPass2455_10
theorem atomReplay2455 : Numerics.SpanFeatureBounds (atomOwner ⟨2455,by decide⟩) (atomSpan ⟨2455,by decide⟩) (atomLeft ⟨2455,by decide⟩) (atomRight ⟨2455,by decide⟩) := by
  have hs : atomSpan ⟨2455,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2455,by decide⟩ = (⟨54875771,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2455,by decide⟩ = (⟨650399,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2455_0_0j0
  · exact n2455_0_0j1
  · exact n2455_0_0j2
  · exact n2455_0_0j3
  · exact n2455_0_0j4
  · exact n2455_0_0j5
  · exact n2455_0_0j6
  · exact n2455_0_0j7
  · exact n2455_0_0j8
  · exact n2455_0_0j9
  · exact n2455_0_0j10
private theorem n2456_0_0j0 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2456_0_0v (by simp) n2456_0_0t0
private theorem n2456_0_0j1 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2456_0_0v (by simp) n2456_0_0t1
private theorem n2456_0_0j2 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2456_0_0v (by simp) n2456_0_0t2
private theorem n2456_0_0j3 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2456_0_0v (by simp) n2456_0_0t3
private theorem n2456_0_0j5 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2456_0_0v (by simp) n2456_0_0t5
private theorem n2456_0_0j6 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2456_0_0v (fun _ => activeSpan124) n2456_0_0t6
private theorem n2456_0_0j7 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2456_0_0v (by simp) n2456_0_0t7
private theorem n2456_0_0j8 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2456_0_0v (by simp) n2456_0_0t8
private theorem n2456_0_0j9 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2456_0_0v (by simp) n2456_0_0t9
private theorem n2456_0_0j4 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2456_valid endpointValue2457_valid endpointPass2456_4
private theorem n2456_0_0j10 : SpanFeatureComponent (atomOwner ⟨2456,by decide⟩) 124 (⟨650399,1048576,by decide,by decide⟩ : ℚ) (⟨6859889,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2456_valid endpointValue2457_valid endpointPass2456_10
theorem atomReplay2456 : Numerics.SpanFeatureBounds (atomOwner ⟨2456,by decide⟩) (atomSpan ⟨2456,by decide⟩) (atomLeft ⟨2456,by decide⟩) (atomRight ⟨2456,by decide⟩) := by
  have hs : atomSpan ⟨2456,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2456,by decide⟩ = (⟨650399,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2456,by decide⟩ = (⟨6859889,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2456_0_0j0
  · exact n2456_0_0j1
  · exact n2456_0_0j2
  · exact n2456_0_0j3
  · exact n2456_0_0j4
  · exact n2456_0_0j5
  · exact n2456_0_0j6
  · exact n2456_0_0j7
  · exact n2456_0_0j8
  · exact n2456_0_0j9
  · exact n2456_0_0j10
private theorem n2457_0_0j0 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2457_0_0v (by simp) n2457_0_0t0
private theorem n2457_0_0j1 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2457_0_0v (by simp) n2457_0_0t1
private theorem n2457_0_0j2 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2457_0_0v (by simp) n2457_0_0t2
private theorem n2457_0_0j3 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2457_0_0v (by simp) n2457_0_0t3
private theorem n2457_0_0j5 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2457_0_0v (by simp) n2457_0_0t5
private theorem n2457_0_0j6 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2457_0_0v (fun _ => activeSpan124) n2457_0_0t6
private theorem n2457_0_0j7 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2457_0_0v (by simp) n2457_0_0t7
private theorem n2457_0_0j8 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2457_0_0v (by simp) n2457_0_0t8
private theorem n2457_0_0j9 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2457_0_0v (by simp) n2457_0_0t9
private theorem n2457_0_0j4 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2457_valid endpointValue2458_valid endpointPass2457_4
private theorem n2457_0_0j10 : SpanFeatureComponent (atomOwner ⟨2457,by decide⟩) 124 (⟨6859889,11059200,by decide,by decide⟩ : ℚ) (⟨17561875,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2457_valid endpointValue2458_valid endpointPass2457_10
theorem atomReplay2457 : Numerics.SpanFeatureBounds (atomOwner ⟨2457,by decide⟩) (atomSpan ⟨2457,by decide⟩) (atomLeft ⟨2457,by decide⟩) (atomRight ⟨2457,by decide⟩) := by
  have hs : atomSpan ⟨2457,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2457,by decide⟩ = (⟨6859889,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2457,by decide⟩ = (⟨17561875,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2457_0_0j0
  · exact n2457_0_0j1
  · exact n2457_0_0j2
  · exact n2457_0_0j3
  · exact n2457_0_0j4
  · exact n2457_0_0j5
  · exact n2457_0_0j6
  · exact n2457_0_0j7
  · exact n2457_0_0j8
  · exact n2457_0_0j9
  · exact n2457_0_0j10
private theorem n2458_0_0j0 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2458_0_0v (by simp) n2458_0_0t0
private theorem n2458_0_0j1 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2458_0_0v (by simp) n2458_0_0t1
private theorem n2458_0_0j2 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2458_0_0v (by simp) n2458_0_0t2
private theorem n2458_0_0j3 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2458_0_0v (by simp) n2458_0_0t3
private theorem n2458_0_0j5 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2458_0_0v (by simp) n2458_0_0t5
private theorem n2458_0_0j6 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2458_0_0v (fun _ => activeSpan124) n2458_0_0t6
private theorem n2458_0_0j7 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2458_0_0v (by simp) n2458_0_0t7
private theorem n2458_0_0j8 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2458_0_0v (by simp) n2458_0_0t8
private theorem n2458_0_0j9 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2458_0_0v (by simp) n2458_0_0t9
private theorem n2458_0_0j4 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2458_valid endpointValue2459_valid endpointPass2458_4
private theorem n2458_0_0j10 : SpanFeatureComponent (atomOwner ⟨2458,by decide⟩) 124 (⟨17561875,28311552,by decide,by decide⟩ : ℚ) (⟨2032691,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2458_valid endpointValue2459_valid endpointPass2458_10
theorem atomReplay2458 : Numerics.SpanFeatureBounds (atomOwner ⟨2458,by decide⟩) (atomSpan ⟨2458,by decide⟩) (atomLeft ⟨2458,by decide⟩) (atomRight ⟨2458,by decide⟩) := by
  have hs : atomSpan ⟨2458,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2458,by decide⟩ = (⟨17561875,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2458,by decide⟩ = (⟨2032691,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2458_0_0j0
  · exact n2458_0_0j1
  · exact n2458_0_0j2
  · exact n2458_0_0j3
  · exact n2458_0_0j4
  · exact n2458_0_0j5
  · exact n2458_0_0j6
  · exact n2458_0_0j7
  · exact n2458_0_0j8
  · exact n2458_0_0j9
  · exact n2458_0_0j10
private theorem n2459_0_0j0 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2459_0_0v (by simp) n2459_0_0t0
private theorem n2459_0_0j1 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2459_0_0v (by simp) n2459_0_0t1
private theorem n2459_0_0j2 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2459_0_0v (by simp) n2459_0_0t2
private theorem n2459_0_0j3 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2459_0_0v (by simp) n2459_0_0t3
private theorem n2459_0_0j5 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2459_0_0v (by simp) n2459_0_0t5
private theorem n2459_0_0j6 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2459_0_0v (fun _ => activeSpan124) n2459_0_0t6
private theorem n2459_0_0j7 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2459_0_0v (by simp) n2459_0_0t7
private theorem n2459_0_0j8 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2459_0_0v (by simp) n2459_0_0t8
private theorem n2459_0_0j9 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2459_0_0v (by simp) n2459_0_0t9
private theorem n2459_0_0j4 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2459_valid endpointValue2460_valid endpointPass2459_4
private theorem n2459_0_0j10 : SpanFeatureComponent (atomOwner ⟨2459,by decide⟩) 124 (⟨2032691,3276800,by decide,by decide⟩ : ℚ) (⟨439076033,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2459_valid endpointValue2460_valid endpointPass2459_10
theorem atomReplay2459 : Numerics.SpanFeatureBounds (atomOwner ⟨2459,by decide⟩) (atomSpan ⟨2459,by decide⟩) (atomLeft ⟨2459,by decide⟩) (atomRight ⟨2459,by decide⟩) := by
  have hs : atomSpan ⟨2459,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2459,by decide⟩ = (⟨2032691,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2459,by decide⟩ = (⟨439076033,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2459_0_0j0
  · exact n2459_0_0j1
  · exact n2459_0_0j2
  · exact n2459_0_0j3
  · exact n2459_0_0j4
  · exact n2459_0_0j5
  · exact n2459_0_0j6
  · exact n2459_0_0j7
  · exact n2459_0_0j8
  · exact n2459_0_0j9
  · exact n2459_0_0j10
private theorem n2460_0_0j0 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2460_0_0v (by simp) n2460_0_0t0
private theorem n2460_0_0j1 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2460_0_0v (by simp) n2460_0_0t1
private theorem n2460_0_0j2 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2460_0_0v (by simp) n2460_0_0t2
private theorem n2460_0_0j3 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2460_0_0v (by simp) n2460_0_0t3
private theorem n2460_0_0j5 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2460_0_0v (by simp) n2460_0_0t5
private theorem n2460_0_0j6 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2460_0_0v (fun _ => activeSpan124) n2460_0_0t6
private theorem n2460_0_0j7 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2460_0_0v (by simp) n2460_0_0t7
private theorem n2460_0_0j8 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2460_0_0v (by simp) n2460_0_0t8
private theorem n2460_0_0j9 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2460_0_0v (by simp) n2460_0_0t9
private theorem n2460_0_0j4 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2460_valid endpointValue2461_valid endpointPass2460_4
private theorem n2460_0_0j10 : SpanFeatureComponent (atomOwner ⟨2460,by decide⟩) 124 (⟨439076033,707788800,by decide,by decide⟩ : ℚ) (⟨67,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2460_valid endpointValue2461_valid endpointPass2460_10
theorem atomReplay2460 : Numerics.SpanFeatureBounds (atomOwner ⟨2460,by decide⟩) (atomSpan ⟨2460,by decide⟩) (atomLeft ⟨2460,by decide⟩) (atomRight ⟨2460,by decide⟩) := by
  have hs : atomSpan ⟨2460,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2460,by decide⟩ = (⟨439076033,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2460,by decide⟩ = (⟨67,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2460_0_0j0
  · exact n2460_0_0j1
  · exact n2460_0_0j2
  · exact n2460_0_0j3
  · exact n2460_0_0j4
  · exact n2460_0_0j5
  · exact n2460_0_0j6
  · exact n2460_0_0j7
  · exact n2460_0_0j8
  · exact n2460_0_0j9
  · exact n2460_0_0j10
private theorem n2461_0_0j0 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2461_0_0v (by simp) n2461_0_0t0
private theorem n2461_0_0j1 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2461_0_0v (by simp) n2461_0_0t1
private theorem n2461_0_0j2 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2461_0_0v (by simp) n2461_0_0t2
private theorem n2461_0_0j3 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2461_0_0v (by simp) n2461_0_0t3
private theorem n2461_0_0j5 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2461_0_0v (by simp) n2461_0_0t5
private theorem n2461_0_0j6 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2461_0_0v (fun _ => activeSpan124) n2461_0_0t6
private theorem n2461_0_0j7 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2461_0_0v (by simp) n2461_0_0t7
private theorem n2461_0_0j8 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2461_0_0v (by simp) n2461_0_0t8
private theorem n2461_0_0j9 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2461_0_0v (by simp) n2461_0_0t9
private theorem n2461_0_0j4 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2461_valid endpointValue2462_valid endpointPass2461_4
private theorem n2461_0_0j10 : SpanFeatureComponent (atomOwner ⟨2461,by decide⟩) 124 (⟨67,108,by decide,by decide⟩ : ℚ) (⟨16263213,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2461_valid endpointValue2462_valid endpointPass2461_10
theorem atomReplay2461 : Numerics.SpanFeatureBounds (atomOwner ⟨2461,by decide⟩) (atomSpan ⟨2461,by decide⟩) (atomLeft ⟨2461,by decide⟩) (atomRight ⟨2461,by decide⟩) := by
  have hs : atomSpan ⟨2461,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2461,by decide⟩ = (⟨67,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2461,by decide⟩ = (⟨16263213,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2461_0_0j0
  · exact n2461_0_0j1
  · exact n2461_0_0j2
  · exact n2461_0_0j3
  · exact n2461_0_0j4
  · exact n2461_0_0j5
  · exact n2461_0_0j6
  · exact n2461_0_0j7
  · exact n2461_0_0j8
  · exact n2461_0_0j9
  · exact n2461_0_0j10
private theorem n2462_0_0j0 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2462_0_0v (by simp) n2462_0_0t0
private theorem n2462_0_0j1 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2462_0_0v (by simp) n2462_0_0t1
private theorem n2462_0_0j2 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2462_0_0v (by simp) n2462_0_0t2
private theorem n2462_0_0j3 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2462_0_0v (by simp) n2462_0_0t3
private theorem n2462_0_0j5 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2462_0_0v (by simp) n2462_0_0t5
private theorem n2462_0_0j6 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2462_0_0v (fun _ => activeSpan124) n2462_0_0t6
private theorem n2462_0_0j7 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2462_0_0v (by simp) n2462_0_0t7
private theorem n2462_0_0j8 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2462_0_0v (by simp) n2462_0_0t8
private theorem n2462_0_0j9 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2462_0_0v (by simp) n2462_0_0t9
private theorem n2462_0_0j4 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2462_valid endpointValue2463_valid endpointPass2462_4
private theorem n2462_0_0j10 : SpanFeatureComponent (atomOwner ⟨2462,by decide⟩) 124 (⟨16263213,26214400,by decide,by decide⟩ : ℚ) (⟨10978067,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2462_valid endpointValue2463_valid endpointPass2462_10
theorem atomReplay2462 : Numerics.SpanFeatureBounds (atomOwner ⟨2462,by decide⟩) (atomSpan ⟨2462,by decide⟩) (atomLeft ⟨2462,by decide⟩) (atomRight ⟨2462,by decide⟩) := by
  have hs : atomSpan ⟨2462,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2462,by decide⟩ = (⟨16263213,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2462,by decide⟩ = (⟨10978067,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2462_0_0j0
  · exact n2462_0_0j1
  · exact n2462_0_0j2
  · exact n2462_0_0j3
  · exact n2462_0_0j4
  · exact n2462_0_0j5
  · exact n2462_0_0j6
  · exact n2462_0_0j7
  · exact n2462_0_0j8
  · exact n2462_0_0j9
  · exact n2462_0_0j10
private theorem n2463_0_0j0 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2463_0_0v (by simp) n2463_0_0t0
private theorem n2463_0_0j1 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2463_0_0v (by simp) n2463_0_0t1
private theorem n2463_0_0j2 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2463_0_0v (by simp) n2463_0_0t2
private theorem n2463_0_0j3 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2463_0_0v (by simp) n2463_0_0t3
private theorem n2463_0_0j5 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2463_0_0v (by simp) n2463_0_0t5
private theorem n2463_0_0j6 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2463_0_0v (fun _ => activeSpan124) n2463_0_0t6
private theorem n2463_0_0j7 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2463_0_0v (by simp) n2463_0_0t7
private theorem n2463_0_0j8 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2463_0_0v (by simp) n2463_0_0t8
private theorem n2463_0_0j9 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2463_0_0v (by simp) n2463_0_0t9
private theorem n2463_0_0j4 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2463_valid endpointValue2464_valid endpointPass2463_4
private theorem n2463_0_0j10 : SpanFeatureComponent (atomOwner ⟨2463,by decide⟩) 124 (⟨10978067,17694720,by decide,by decide⟩ : ℚ) (⟨5204513,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2463_valid endpointValue2464_valid endpointPass2463_10
theorem atomReplay2463 : Numerics.SpanFeatureBounds (atomOwner ⟨2463,by decide⟩) (atomSpan ⟨2463,by decide⟩) (atomLeft ⟨2463,by decide⟩) (atomRight ⟨2463,by decide⟩) := by
  have hs : atomSpan ⟨2463,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2463,by decide⟩ = (⟨10978067,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2463,by decide⟩ = (⟨5204513,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2463_0_0j0
  · exact n2463_0_0j1
  · exact n2463_0_0j2
  · exact n2463_0_0j3
  · exact n2463_0_0j4
  · exact n2463_0_0j5
  · exact n2463_0_0j6
  · exact n2463_0_0j7
  · exact n2463_0_0j8
  · exact n2463_0_0j9
  · exact n2463_0_0j10

theorem replayPart76 : CoversIndices AtomReplayed 2432 2464 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2432 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2432
  · intro h
    exact atomReplay2433
  · intro h
    exact atomReplay2434
  · intro h
    exact atomReplay2435
  · intro h
    exact atomReplay2436
  · intro h
    exact atomReplay2437
  · intro h
    exact atomReplay2438
  · intro h
    exact atomReplay2439
  · intro h
    exact atomReplay2440
  · intro h
    exact atomReplay2441
  · intro h
    exact atomReplay2442
  · intro h
    exact atomReplay2443
  · intro h
    exact atomReplay2444
  · intro h
    exact atomReplay2445
  · intro h
    exact atomReplay2446
  · intro h
    exact atomReplay2447
  · intro h
    exact atomReplay2448
  · intro h
    exact atomReplay2449
  · intro h
    exact atomReplay2450
  · intro h
    exact atomReplay2451
  · intro h
    exact atomReplay2452
  · intro h
    exact atomReplay2453
  · intro h
    exact atomReplay2454
  · intro h
    exact atomReplay2455
  · intro h
    exact atomReplay2456
  · intro h
    exact atomReplay2457
  · intro h
    exact atomReplay2458
  · intro h
    exact atomReplay2459
  · intro h
    exact atomReplay2460
  · intro h
    exact atomReplay2461
  · intro h
    exact atomReplay2462
  · intro h
    exact atomReplay2463
end Frankl.CertificateFeature
