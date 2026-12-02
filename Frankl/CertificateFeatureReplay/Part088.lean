import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part088
import Frankl.CertificateFeatureReplay.Part086
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2816_0_0j0 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2816_0_0v (by simp) n2816_0_0t0
private theorem n2816_0_0j1 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2816_0_0v (by simp) n2816_0_0t1
private theorem n2816_0_0j2 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2816_0_0v (by simp) n2816_0_0t2
private theorem n2816_0_0j3 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2816_0_0v (by simp) n2816_0_0t3
private theorem n2816_0_0j5 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2816_0_0v (by simp) n2816_0_0t5
private theorem n2816_0_0j6 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2816_0_0v (fun _ => activeSpan124) n2816_0_0t6
private theorem n2816_0_0j7 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2816_0_0v (by simp) n2816_0_0t7
private theorem n2816_0_0j8 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2816_0_0v (by simp) n2816_0_0t8
private theorem n2816_0_0j9 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2816_0_0v (by simp) n2816_0_0t9
private theorem n2816_0_0j4 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2816_valid endpointValue2817_valid endpointPass2816_4
private theorem n2816_0_0j10 : SpanFeatureComponent (atomOwner ⟨2816,by decide⟩) 124 (⟨130839287,209715200,by decide,by decide⟩ : ℚ) (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2816_valid endpointValue2817_valid endpointPass2816_10
theorem atomReplay2816 : Numerics.SpanFeatureBounds (atomOwner ⟨2816,by decide⟩) (atomSpan ⟨2816,by decide⟩) (atomLeft ⟨2816,by decide⟩) (atomRight ⟨2816,by decide⟩) := by
  have hs : atomSpan ⟨2816,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2816,by decide⟩ = (⟨130839287,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2816,by decide⟩ = (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2816_0_0j0
  · exact n2816_0_0j1
  · exact n2816_0_0j2
  · exact n2816_0_0j3
  · exact n2816_0_0j4
  · exact n2816_0_0j5
  · exact n2816_0_0j6
  · exact n2816_0_0j7
  · exact n2816_0_0j8
  · exact n2816_0_0j9
  · exact n2816_0_0j10
private theorem n2817_0_0j0 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2817_0_0v (by simp) n2817_0_0t0
private theorem n2817_0_0j1 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2817_0_0v (by simp) n2817_0_0t1
private theorem n2817_0_0j2 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2817_0_0v (by simp) n2817_0_0t2
private theorem n2817_0_0j3 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2817_0_0v (by simp) n2817_0_0t3
private theorem n2817_0_0j5 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2817_0_0v (by simp) n2817_0_0t5
private theorem n2817_0_0j6 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2817_0_0v (fun _ => activeSpan124) n2817_0_0t6
private theorem n2817_0_0j7 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2817_0_0v (by simp) n2817_0_0t7
private theorem n2817_0_0j8 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2817_0_0v (by simp) n2817_0_0t8
private theorem n2817_0_0j9 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2817_0_0v (by simp) n2817_0_0t9
private theorem n2817_0_0j4 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2817_valid endpointValue2818_valid endpointPass2817_4
private theorem n2817_0_0j10 : SpanFeatureComponent (atomOwner ⟨2817,by decide⟩) 124 (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) (⟨11039857,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2817_valid endpointValue2818_valid endpointPass2817_10
theorem atomReplay2817 : Numerics.SpanFeatureBounds (atomOwner ⟨2817,by decide⟩) (atomSpan ⟨2817,by decide⟩) (atomLeft ⟨2817,by decide⟩) (atomRight ⟨2817,by decide⟩) := by
  have hs : atomSpan ⟨2817,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2817,by decide⟩ = (⟨28261660409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2817,by decide⟩ = (⟨11039857,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2817_0_0j0
  · exact n2817_0_0j1
  · exact n2817_0_0j2
  · exact n2817_0_0j3
  · exact n2817_0_0j4
  · exact n2817_0_0j5
  · exact n2817_0_0j6
  · exact n2817_0_0j7
  · exact n2817_0_0j8
  · exact n2817_0_0j9
  · exact n2817_0_0j10
private theorem n2818_0_0j0 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2818_0_0v (by simp) n2818_0_0t0
private theorem n2818_0_0j1 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2818_0_0v (by simp) n2818_0_0t1
private theorem n2818_0_0j2 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2818_0_0v (by simp) n2818_0_0t2
private theorem n2818_0_0j3 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2818_0_0v (by simp) n2818_0_0t3
private theorem n2818_0_0j5 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2818_0_0v (by simp) n2818_0_0t5
private theorem n2818_0_0j6 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2818_0_0v (fun _ => activeSpan124) n2818_0_0t6
private theorem n2818_0_0j7 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2818_0_0v (by simp) n2818_0_0t7
private theorem n2818_0_0j8 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2818_0_0v (by simp) n2818_0_0t8
private theorem n2818_0_0j9 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2818_0_0v (by simp) n2818_0_0t9
private theorem n2818_0_0j4 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2818_valid endpointValue2819_valid endpointPass2818_4
private theorem n2818_0_0j10 : SpanFeatureComponent (atomOwner ⟨2818,by decide⟩) 124 (⟨11039857,17694720,by decide,by decide⟩ : ℚ) (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2818_valid endpointValue2819_valid endpointPass2818_10
theorem atomReplay2818 : Numerics.SpanFeatureBounds (atomOwner ⟨2818,by decide⟩) (atomSpan ⟨2818,by decide⟩) (atomLeft ⟨2818,by decide⟩) (atomRight ⟨2818,by decide⟩) := by
  have hs : atomSpan ⟨2818,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2818,by decide⟩ = (⟨11039857,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2818,by decide⟩ = (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2818_0_0j0
  · exact n2818_0_0j1
  · exact n2818_0_0j2
  · exact n2818_0_0j3
  · exact n2818_0_0j4
  · exact n2818_0_0j5
  · exact n2818_0_0j6
  · exact n2818_0_0j7
  · exact n2818_0_0j8
  · exact n2818_0_0j9
  · exact n2818_0_0j10
private theorem n2819_0_0j0 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2819_0_0v (by simp) n2819_0_0t0
private theorem n2819_0_0j1 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2819_0_0v (by simp) n2819_0_0t1
private theorem n2819_0_0j2 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2819_0_0v (by simp) n2819_0_0t2
private theorem n2819_0_0j3 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2819_0_0v (by simp) n2819_0_0t3
private theorem n2819_0_0j5 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2819_0_0v (by simp) n2819_0_0t5
private theorem n2819_0_0j6 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2819_0_0v (fun _ => activeSpan124) n2819_0_0t6
private theorem n2819_0_0j7 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2819_0_0v (by simp) n2819_0_0t7
private theorem n2819_0_0j8 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2819_0_0v (by simp) n2819_0_0t8
private theorem n2819_0_0j9 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2819_0_0v (by simp) n2819_0_0t9
private theorem n2819_0_0j4 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2819_valid endpointValue2820_valid endpointPass2819_4
private theorem n2819_0_0j10 : SpanFeatureComponent (atomOwner ⟨2819,by decide⟩) 124 (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) (⟨141313891,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2819_valid endpointValue2820_valid endpointPass2819_10
theorem atomReplay2819 : Numerics.SpanFeatureBounds (atomOwner ⟨2819,by decide⟩) (atomSpan ⟨2819,by decide⟩) (atomLeft ⟨2819,by decide⟩) (atomRight ⟨2819,by decide⟩) := by
  have hs : atomSpan ⟨2819,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2819,by decide⟩ = (⟨1046755797,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2819,by decide⟩ = (⟨141313891,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2819_0_0j0
  · exact n2819_0_0j1
  · exact n2819_0_0j2
  · exact n2819_0_0j3
  · exact n2819_0_0j4
  · exact n2819_0_0j5
  · exact n2819_0_0j6
  · exact n2819_0_0j7
  · exact n2819_0_0j8
  · exact n2819_0_0j9
  · exact n2819_0_0j10
private theorem n2820_0_0j0 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2820_0_0v (by simp) n2820_0_0t0
private theorem n2820_0_0j1 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2820_0_0v (by simp) n2820_0_0t1
private theorem n2820_0_0j2 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2820_0_0v (by simp) n2820_0_0t2
private theorem n2820_0_0j3 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2820_0_0v (by simp) n2820_0_0t3
private theorem n2820_0_0j5 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2820_0_0v (by simp) n2820_0_0t5
private theorem n2820_0_0j6 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2820_0_0v (fun _ => activeSpan124) n2820_0_0t6
private theorem n2820_0_0j7 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2820_0_0v (by simp) n2820_0_0t7
private theorem n2820_0_0j8 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2820_0_0v (by simp) n2820_0_0t8
private theorem n2820_0_0j9 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2820_0_0v (by simp) n2820_0_0t9
private theorem n2820_0_0j4 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2820_valid endpointValue2821_valid endpointPass2820_4
private theorem n2820_0_0j10 : SpanFeatureComponent (atomOwner ⟨2820,by decide⟩) 124 (⟨141313891,226492416,by decide,by decide⟩ : ℚ) (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2820_valid endpointValue2821_valid endpointPass2820_10
theorem atomReplay2820 : Numerics.SpanFeatureBounds (atomOwner ⟨2820,by decide⟩) (atomSpan ⟨2820,by decide⟩) (atomLeft ⟨2820,by decide⟩) (atomRight ⟨2820,by decide⟩) := by
  have hs : atomSpan ⟨2820,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2820,by decide⟩ = (⟨141313891,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2820,by decide⟩ = (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2820_0_0j0
  · exact n2820_0_0j1
  · exact n2820_0_0j2
  · exact n2820_0_0j3
  · exact n2820_0_0j4
  · exact n2820_0_0j5
  · exact n2820_0_0j6
  · exact n2820_0_0j7
  · exact n2820_0_0j8
  · exact n2820_0_0j9
  · exact n2820_0_0j10
private theorem n2821_0_0j0 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2821_0_0v (by simp) n2821_0_0t0
private theorem n2821_0_0j1 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2821_0_0v (by simp) n2821_0_0t1
private theorem n2821_0_0j2 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2821_0_0v (by simp) n2821_0_0t2
private theorem n2821_0_0j3 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2821_0_0v (by simp) n2821_0_0t3
private theorem n2821_0_0j5 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2821_0_0v (by simp) n2821_0_0t5
private theorem n2821_0_0j6 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2821_0_0v (fun _ => activeSpan124) n2821_0_0t6
private theorem n2821_0_0j7 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2821_0_0v (by simp) n2821_0_0t7
private theorem n2821_0_0j8 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2821_0_0v (by simp) n2821_0_0t8
private theorem n2821_0_0j9 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2821_0_0v (by simp) n2821_0_0t9
private theorem n2821_0_0j4 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2821_valid endpointValue2822_valid endpointPass2821_4
private theorem n2821_0_0j10 : SpanFeatureComponent (atomOwner ⟨2821,by decide⟩) 124 (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) (⟨16356203,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2821_valid endpointValue2822_valid endpointPass2821_10
theorem atomReplay2821 : Numerics.SpanFeatureBounds (atomOwner ⟨2821,by decide⟩) (atomSpan ⟨2821,by decide⟩) (atomLeft ⟨2821,by decide⟩) (atomRight ⟨2821,by decide⟩) := by
  have hs : atomSpan ⟨2821,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2821,by decide⟩ = (⟨28263148957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2821,by decide⟩ = (⟨16356203,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2821_0_0j0
  · exact n2821_0_0j1
  · exact n2821_0_0j2
  · exact n2821_0_0j3
  · exact n2821_0_0j4
  · exact n2821_0_0j5
  · exact n2821_0_0j6
  · exact n2821_0_0j7
  · exact n2821_0_0j8
  · exact n2821_0_0j9
  · exact n2821_0_0j10
private theorem n2822_0_0j0 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2822_0_0v (by simp) n2822_0_0t0
private theorem n2822_0_0j1 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2822_0_0v (by simp) n2822_0_0t1
private theorem n2822_0_0j2 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2822_0_0v (by simp) n2822_0_0t2
private theorem n2822_0_0j3 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2822_0_0v (by simp) n2822_0_0t3
private theorem n2822_0_0j5 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2822_0_0v (by simp) n2822_0_0t5
private theorem n2822_0_0j6 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2822_0_0v (fun _ => activeSpan124) n2822_0_0t6
private theorem n2822_0_0j7 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2822_0_0v (by simp) n2822_0_0t7
private theorem n2822_0_0j8 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2822_0_0v (by simp) n2822_0_0t8
private theorem n2822_0_0j9 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2822_0_0v (by simp) n2822_0_0t9
private theorem n2822_0_0j4 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2822_valid endpointValue2823_valid endpointPass2822_4
private theorem n2822_0_0j10 : SpanFeatureComponent (atomOwner ⟨2822,by decide⟩) 124 (⟨16356203,26214400,by decide,by decide⟩ : ℚ) (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2822_valid endpointValue2823_valid endpointPass2822_10
theorem atomReplay2822 : Numerics.SpanFeatureBounds (atomOwner ⟨2822,by decide⟩) (atomSpan ⟨2822,by decide⟩) (atomLeft ⟨2822,by decide⟩) (atomRight ⟨2822,by decide⟩) := by
  have hs : atomSpan ⟨2822,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2822,by decide⟩ = (⟨16356203,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2822,by decide⟩ = (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2822_0_0j0
  · exact n2822_0_0j1
  · exact n2822_0_0j2
  · exact n2822_0_0j3
  · exact n2822_0_0j4
  · exact n2822_0_0j5
  · exact n2822_0_0j6
  · exact n2822_0_0j7
  · exact n2822_0_0j8
  · exact n2822_0_0j9
  · exact n2822_0_0j10
private theorem n2823_0_0j0 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2823_0_0v (by simp) n2823_0_0t0
private theorem n2823_0_0j1 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2823_0_0v (by simp) n2823_0_0t1
private theorem n2823_0_0j2 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2823_0_0v (by simp) n2823_0_0t2
private theorem n2823_0_0j3 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2823_0_0v (by simp) n2823_0_0t3
private theorem n2823_0_0j5 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2823_0_0v (by simp) n2823_0_0t5
private theorem n2823_0_0j6 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2823_0_0v (fun _ => activeSpan124) n2823_0_0t6
private theorem n2823_0_0j7 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2823_0_0v (by simp) n2823_0_0t7
private theorem n2823_0_0j8 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2823_0_0v (by simp) n2823_0_0t8
private theorem n2823_0_0j9 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2823_0_0v (by simp) n2823_0_0t9
private theorem n2823_0_0j4 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2823_valid endpointValue2824_valid endpointPass2823_4
private theorem n2823_0_0j10 : SpanFeatureComponent (atomOwner ⟨2823,by decide⟩) 124 (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2823_valid endpointValue2824_valid endpointPass2823_10
theorem atomReplay2823 : Numerics.SpanFeatureBounds (atomOwner ⟨2823,by decide⟩) (atomSpan ⟨2823,by decide⟩) (atomLeft ⟨2823,by decide⟩) (atomRight ⟨2823,by decide⟩) := by
  have hs : atomSpan ⟨2823,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2823,by decide⟩ = (⟨1130555507,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2823,by decide⟩ = (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2823_0_0j0
  · exact n2823_0_0j1
  · exact n2823_0_0j2
  · exact n2823_0_0j3
  · exact n2823_0_0j4
  · exact n2823_0_0j5
  · exact n2823_0_0j6
  · exact n2823_0_0j7
  · exact n2823_0_0j8
  · exact n2823_0_0j9
  · exact n2823_0_0j10
private theorem n2824_0_0j0 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2824_0_0v (by simp) n2824_0_0t0
private theorem n2824_0_0j1 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2824_0_0v (by simp) n2824_0_0t1
private theorem n2824_0_0j2 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2824_0_0v (by simp) n2824_0_0t2
private theorem n2824_0_0j3 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2824_0_0v (by simp) n2824_0_0t3
private theorem n2824_0_0j5 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2824_0_0v (by simp) n2824_0_0t5
private theorem n2824_0_0j6 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2824_0_0v (fun _ => activeSpan124) n2824_0_0t6
private theorem n2824_0_0j7 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2824_0_0v (by simp) n2824_0_0t7
private theorem n2824_0_0j8 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2824_0_0v (by simp) n2824_0_0t8
private theorem n2824_0_0j9 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2824_0_0v (by simp) n2824_0_0t9
private theorem n2824_0_0j4 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2824_valid endpointValue2825_valid endpointPass2824_4
private theorem n2824_0_0j10 : SpanFeatureComponent (atomOwner ⟨2824,by decide⟩) 124 (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) (⟨41873515,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2824_valid endpointValue2825_valid endpointPass2824_10
theorem atomReplay2824 : Numerics.SpanFeatureBounds (atomOwner ⟨2824,by decide⟩) (atomSpan ⟨2824,by decide⟩) (atomLeft ⟨2824,by decide⟩) (atomRight ⟨2824,by decide⟩) := by
  have hs : atomSpan ⟨2824,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2824,by decide⟩ = (⟨3533031953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2824,by decide⟩ = (⟨41873515,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2824_0_0j0
  · exact n2824_0_0j1
  · exact n2824_0_0j2
  · exact n2824_0_0j3
  · exact n2824_0_0j4
  · exact n2824_0_0j5
  · exact n2824_0_0j6
  · exact n2824_0_0j7
  · exact n2824_0_0j8
  · exact n2824_0_0j9
  · exact n2824_0_0j10
private theorem n2825_0_0j0 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2825_0_0v (by simp) n2825_0_0t0
private theorem n2825_0_0j1 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2825_0_0v (by simp) n2825_0_0t1
private theorem n2825_0_0j2 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2825_0_0v (by simp) n2825_0_0t2
private theorem n2825_0_0j3 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2825_0_0v (by simp) n2825_0_0t3
private theorem n2825_0_0j5 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2825_0_0v (by simp) n2825_0_0t5
private theorem n2825_0_0j6 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2825_0_0v (fun _ => activeSpan124) n2825_0_0t6
private theorem n2825_0_0j7 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2825_0_0v (by simp) n2825_0_0t7
private theorem n2825_0_0j8 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2825_0_0v (by simp) n2825_0_0t8
private theorem n2825_0_0j9 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2825_0_0v (by simp) n2825_0_0t9
private theorem n2825_0_0j4 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2825_valid endpointValue2826_valid endpointPass2825_4
private theorem n2825_0_0j10 : SpanFeatureComponent (atomOwner ⟨2825,by decide⟩) 124 (⟨41873515,67108864,by decide,by decide⟩ : ℚ) (⟨862579,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2825_valid endpointValue2826_valid endpointPass2825_10
theorem atomReplay2825 : Numerics.SpanFeatureBounds (atomOwner ⟨2825,by decide⟩) (atomSpan ⟨2825,by decide⟩) (atomLeft ⟨2825,by decide⟩) (atomRight ⟨2825,by decide⟩) := by
  have hs : atomSpan ⟨2825,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2825,by decide⟩ = (⟨41873515,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2825,by decide⟩ = (⟨862579,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2825_0_0j0
  · exact n2825_0_0j1
  · exact n2825_0_0j2
  · exact n2825_0_0j3
  · exact n2825_0_0j4
  · exact n2825_0_0j5
  · exact n2825_0_0j6
  · exact n2825_0_0j7
  · exact n2825_0_0j8
  · exact n2825_0_0j9
  · exact n2825_0_0j10
private theorem n2826_0_0j0 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2826_0_0v (by simp) n2826_0_0t0
private theorem n2826_0_0j1 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2826_0_0v (by simp) n2826_0_0t1
private theorem n2826_0_0j2 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2826_0_0v (by simp) n2826_0_0t2
private theorem n2826_0_0j3 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2826_0_0v (by simp) n2826_0_0t3
private theorem n2826_0_0j5 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2826_0_0v (by simp) n2826_0_0t5
private theorem n2826_0_0j6 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2826_0_0v (fun _ => activeSpan124) n2826_0_0t6
private theorem n2826_0_0j7 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2826_0_0v (by simp) n2826_0_0t7
private theorem n2826_0_0j8 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2826_0_0v (by simp) n2826_0_0t8
private theorem n2826_0_0j9 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2826_0_0v (by simp) n2826_0_0t9
private theorem n2826_0_0j4 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2826_valid endpointValue2827_valid endpointPass2826_4
private theorem n2826_0_0j10 : SpanFeatureComponent (atomOwner ⟨2826,by decide⟩) 124 (⟨862579,1382400,by decide,by decide⟩ : ℚ) (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2826_valid endpointValue2827_valid endpointPass2826_10
theorem atomReplay2826 : Numerics.SpanFeatureBounds (atomOwner ⟨2826,by decide⟩) (atomSpan ⟨2826,by decide⟩) (atomLeft ⟨2826,by decide⟩) (atomRight ⟨2826,by decide⟩) := by
  have hs : atomSpan ⟨2826,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2826,by decide⟩ = (⟨862579,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2826,by decide⟩ = (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2826_0_0j0
  · exact n2826_0_0j1
  · exact n2826_0_0j2
  · exact n2826_0_0j3
  · exact n2826_0_0j4
  · exact n2826_0_0j5
  · exact n2826_0_0j6
  · exact n2826_0_0j7
  · exact n2826_0_0j8
  · exact n2826_0_0j9
  · exact n2826_0_0j10
private theorem n2827_0_0j0 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2827_0_0v (by simp) n2827_0_0t0
private theorem n2827_0_0j1 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2827_0_0v (by simp) n2827_0_0t1
private theorem n2827_0_0j2 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2827_0_0v (by simp) n2827_0_0t2
private theorem n2827_0_0j3 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2827_0_0v (by simp) n2827_0_0t3
private theorem n2827_0_0j5 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2827_0_0v (by simp) n2827_0_0t5
private theorem n2827_0_0j6 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2827_0_0v (fun _ => activeSpan124) n2827_0_0t6
private theorem n2827_0_0j7 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2827_0_0v (by simp) n2827_0_0t7
private theorem n2827_0_0j8 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2827_0_0v (by simp) n2827_0_0t8
private theorem n2827_0_0j9 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2827_0_0v (by simp) n2827_0_0t9
private theorem n2827_0_0j4 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2827_valid endpointValue2828_valid endpointPass2827_4
private theorem n2827_0_0j10 : SpanFeatureComponent (atomOwner ⟨2827,by decide⟩) 124 (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) (⟨26171961,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2827_valid endpointValue2828_valid endpointPass2827_10
theorem atomReplay2827 : Numerics.SpanFeatureBounds (atomOwner ⟨2827,by decide⟩) (atomSpan ⟨2827,by decide⟩) (atomLeft ⟨2827,by decide⟩) (atomRight ⟨2827,by decide⟩) := by
  have hs : atomSpan ⟨2827,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2827,by decide⟩ = (⟨28265353759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2827,by decide⟩ = (⟨26171961,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2827_0_0j0
  · exact n2827_0_0j1
  · exact n2827_0_0j2
  · exact n2827_0_0j3
  · exact n2827_0_0j4
  · exact n2827_0_0j5
  · exact n2827_0_0j6
  · exact n2827_0_0j7
  · exact n2827_0_0j8
  · exact n2827_0_0j9
  · exact n2827_0_0j10
private theorem n2828_0_0j0 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2828_0_0v (by simp) n2828_0_0t0
private theorem n2828_0_0j1 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2828_0_0v (by simp) n2828_0_0t1
private theorem n2828_0_0j2 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2828_0_0v (by simp) n2828_0_0t2
private theorem n2828_0_0j3 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2828_0_0v (by simp) n2828_0_0t3
private theorem n2828_0_0j5 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2828_0_0v (by simp) n2828_0_0t5
private theorem n2828_0_0j6 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2828_0_0v (fun _ => activeSpan124) n2828_0_0t6
private theorem n2828_0_0j7 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2828_0_0v (by simp) n2828_0_0t7
private theorem n2828_0_0j8 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2828_0_0v (by simp) n2828_0_0t8
private theorem n2828_0_0j9 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2828_0_0v (by simp) n2828_0_0t9
private theorem n2828_0_0j4 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2828_valid endpointValue2829_valid endpointPass2828_4
private theorem n2828_0_0j10 : SpanFeatureComponent (atomOwner ⟨2828,by decide⟩) 124 (⟨26171961,41943040,by decide,by decide⟩ : ℚ) (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2828_valid endpointValue2829_valid endpointPass2828_10
theorem atomReplay2828 : Numerics.SpanFeatureBounds (atomOwner ⟨2828,by decide⟩) (atomSpan ⟨2828,by decide⟩) (atomLeft ⟨2828,by decide⟩) (atomRight ⟨2828,by decide⟩) := by
  have hs : atomSpan ⟨2828,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2828,by decide⟩ = (⟨26171961,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2828,by decide⟩ = (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2828_0_0j0
  · exact n2828_0_0j1
  · exact n2828_0_0j2
  · exact n2828_0_0j3
  · exact n2828_0_0j4
  · exact n2828_0_0j5
  · exact n2828_0_0j6
  · exact n2828_0_0j7
  · exact n2828_0_0j8
  · exact n2828_0_0j9
  · exact n2828_0_0j10
private theorem n2829_0_0j0 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2829_0_0v (by simp) n2829_0_0t0
private theorem n2829_0_0j1 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2829_0_0v (by simp) n2829_0_0t1
private theorem n2829_0_0j2 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2829_0_0v (by simp) n2829_0_0t2
private theorem n2829_0_0j3 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2829_0_0v (by simp) n2829_0_0t3
private theorem n2829_0_0j5 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2829_0_0v (by simp) n2829_0_0t5
private theorem n2829_0_0j6 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2829_0_0v (fun _ => activeSpan124) n2829_0_0t6
private theorem n2829_0_0j7 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2829_0_0v (by simp) n2829_0_0t7
private theorem n2829_0_0j8 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2829_0_0v (by simp) n2829_0_0t8
private theorem n2829_0_0j9 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2829_0_0v (by simp) n2829_0_0t9
private theorem n2829_0_0j4 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2829_valid endpointValue2830_valid endpointPass2829_4
private theorem n2829_0_0j10 : SpanFeatureComponent (atomOwner ⟨2829,by decide⟩) 124 (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) (⟨17666527,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2829_valid endpointValue2830_valid endpointPass2829_10
theorem atomReplay2829 : Numerics.SpanFeatureBounds (atomOwner ⟨2829,by decide⟩) (atomSpan ⟨2829,by decide⟩) (atomLeft ⟨2829,by decide⟩) (atomRight ⟨2829,by decide⟩) := by
  have hs : atomSpan ⟨2829,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2829,by decide⟩ = (⟨28266081029,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2829,by decide⟩ = (⟨17666527,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2829_0_0j0
  · exact n2829_0_0j1
  · exact n2829_0_0j2
  · exact n2829_0_0j3
  · exact n2829_0_0j4
  · exact n2829_0_0j5
  · exact n2829_0_0j6
  · exact n2829_0_0j7
  · exact n2829_0_0j8
  · exact n2829_0_0j9
  · exact n2829_0_0j10
private theorem n2830_0_0j0 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2830_0_0v (by simp) n2830_0_0t0
private theorem n2830_0_0j1 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2830_0_0v (by simp) n2830_0_0t1
private theorem n2830_0_0j2 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2830_0_0v (by simp) n2830_0_0t2
private theorem n2830_0_0j3 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2830_0_0v (by simp) n2830_0_0t3
private theorem n2830_0_0j5 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2830_0_0v (by simp) n2830_0_0t5
private theorem n2830_0_0j6 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2830_0_0v (fun _ => activeSpan124) n2830_0_0t6
private theorem n2830_0_0j7 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2830_0_0v (by simp) n2830_0_0t7
private theorem n2830_0_0j8 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2830_0_0v (by simp) n2830_0_0t8
private theorem n2830_0_0j9 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2830_0_0v (by simp) n2830_0_0t9
private theorem n2830_0_0j4 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2830_valid endpointValue2831_valid endpointPass2830_4
private theorem n2830_0_0j10 : SpanFeatureComponent (atomOwner ⟨2830,by decide⟩) 124 (⟨17666527,28311552,by decide,by decide⟩ : ℚ) (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2830_valid endpointValue2831_valid endpointPass2830_10
theorem atomReplay2830 : Numerics.SpanFeatureBounds (atomOwner ⟨2830,by decide⟩) (atomSpan ⟨2830,by decide⟩) (atomLeft ⟨2830,by decide⟩) (atomRight ⟨2830,by decide⟩) := by
  have hs : atomSpan ⟨2830,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2830,by decide⟩ = (⟨17666527,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2830,by decide⟩ = (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2830_0_0j0
  · exact n2830_0_0j1
  · exact n2830_0_0j2
  · exact n2830_0_0j3
  · exact n2830_0_0j4
  · exact n2830_0_0j5
  · exact n2830_0_0j6
  · exact n2830_0_0j7
  · exact n2830_0_0j8
  · exact n2830_0_0j9
  · exact n2830_0_0j10
private theorem n2831_0_0j0 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2831_0_0v (by simp) n2831_0_0t0
private theorem n2831_0_0j1 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2831_0_0v (by simp) n2831_0_0t1
private theorem n2831_0_0j2 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2831_0_0v (by simp) n2831_0_0t2
private theorem n2831_0_0j3 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2831_0_0v (by simp) n2831_0_0t3
private theorem n2831_0_0j5 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2831_0_0v (by simp) n2831_0_0t5
private theorem n2831_0_0j6 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2831_0_0v (fun _ => activeSpan124) n2831_0_0t6
private theorem n2831_0_0j7 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2831_0_0v (by simp) n2831_0_0t7
private theorem n2831_0_0j8 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2831_0_0v (by simp) n2831_0_0t8
private theorem n2831_0_0j9 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2831_0_0v (by simp) n2831_0_0t9
private theorem n2831_0_0j4 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2831_valid endpointValue2832_valid endpointPass2831_4
private theorem n2831_0_0j10 : SpanFeatureComponent (atomOwner ⟨2831,by decide⟩) 124 (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2831_valid endpointValue2832_valid endpointPass2831_10
theorem atomReplay2831 : Numerics.SpanFeatureBounds (atomOwner ⟨2831,by decide⟩) (atomSpan ⟨2831,by decide⟩) (atomLeft ⟨2831,by decide⟩) (atomRight ⟨2831,by decide⟩) := by
  have hs : atomSpan ⟨2831,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2831,by decide⟩ = (⟨1046918681,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2831,by decide⟩ = (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2831_0_0j0
  · exact n2831_0_0j1
  · exact n2831_0_0j2
  · exact n2831_0_0j3
  · exact n2831_0_0j4
  · exact n2831_0_0j5
  · exact n2831_0_0j6
  · exact n2831_0_0j7
  · exact n2831_0_0j8
  · exact n2831_0_0j9
  · exact n2831_0_0j10
private theorem n2832_0_0j0 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2832_0_0v (by simp) n2832_0_0t0
private theorem n2832_0_0j1 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2832_0_0v (by simp) n2832_0_0t1
private theorem n2832_0_0j2 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2832_0_0v (by simp) n2832_0_0t2
private theorem n2832_0_0j3 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2832_0_0v (by simp) n2832_0_0t3
private theorem n2832_0_0j5 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2832_0_0v (by simp) n2832_0_0t5
private theorem n2832_0_0j6 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2832_0_0v (fun _ => activeSpan124) n2832_0_0t6
private theorem n2832_0_0j7 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2832_0_0v (by simp) n2832_0_0t7
private theorem n2832_0_0j8 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2832_0_0v (by simp) n2832_0_0t8
private theorem n2832_0_0j9 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2832_0_0v (by simp) n2832_0_0t9
private theorem n2832_0_0j4 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2832_valid endpointValue2833_valid endpointPass2832_4
private theorem n2832_0_0j10 : SpanFeatureComponent (atomOwner ⟨2832,by decide⟩) 124 (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2832_valid endpointValue2833_valid endpointPass2832_10
theorem atomReplay2832 : Numerics.SpanFeatureBounds (atomOwner ⟨2832,by decide⟩) (atomSpan ⟨2832,by decide⟩) (atomLeft ⟨2832,by decide⟩) (atomRight ⟨2832,by decide⟩) := by
  have hs : atomSpan ⟨2832,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2832,by decide⟩ = (⟨3533395573,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2832,by decide⟩ = (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2832_0_0j0
  · exact n2832_0_0j1
  · exact n2832_0_0j2
  · exact n2832_0_0j3
  · exact n2832_0_0j4
  · exact n2832_0_0j5
  · exact n2832_0_0j6
  · exact n2832_0_0j7
  · exact n2832_0_0j8
  · exact n2832_0_0j9
  · exact n2832_0_0j10
private theorem n2833_0_0j0 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2833_0_0v (by simp) n2833_0_0t0
private theorem n2833_0_0j1 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2833_0_0v (by simp) n2833_0_0t1
private theorem n2833_0_0j2 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2833_0_0v (by simp) n2833_0_0t2
private theorem n2833_0_0j3 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2833_0_0v (by simp) n2833_0_0t3
private theorem n2833_0_0j5 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2833_0_0v (by simp) n2833_0_0t5
private theorem n2833_0_0j6 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2833_0_0v (fun _ => activeSpan124) n2833_0_0t6
private theorem n2833_0_0j7 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2833_0_0v (by simp) n2833_0_0t7
private theorem n2833_0_0j8 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2833_0_0v (by simp) n2833_0_0t8
private theorem n2833_0_0j9 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2833_0_0v (by simp) n2833_0_0t9
private theorem n2833_0_0j4 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2833_valid endpointValue2834_valid endpointPass2833_4
private theorem n2833_0_0j10 : SpanFeatureComponent (atomOwner ⟨2833,by decide⟩) 124 (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) (⟨2044841,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2833_valid endpointValue2834_valid endpointPass2833_10
theorem atomReplay2833 : Numerics.SpanFeatureBounds (atomOwner ⟨2833,by decide⟩) (atomSpan ⟨2833,by decide⟩) (atomLeft ⟨2833,by decide⟩) (atomRight ⟨2833,by decide⟩) := by
  have hs : atomSpan ⟨2833,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2833,by decide⟩ = (⟨5653504757,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2833,by decide⟩ = (⟨2044841,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2833_0_0j0
  · exact n2833_0_0j1
  · exact n2833_0_0j2
  · exact n2833_0_0j3
  · exact n2833_0_0j4
  · exact n2833_0_0j5
  · exact n2833_0_0j6
  · exact n2833_0_0j7
  · exact n2833_0_0j8
  · exact n2833_0_0j9
  · exact n2833_0_0j10
private theorem n2834_0_0j0 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2834_0_0v (by simp) n2834_0_0t0
private theorem n2834_0_0j1 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2834_0_0v (by simp) n2834_0_0t1
private theorem n2834_0_0j2 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2834_0_0v (by simp) n2834_0_0t2
private theorem n2834_0_0j3 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2834_0_0v (by simp) n2834_0_0t3
private theorem n2834_0_0j5 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2834_0_0v (by simp) n2834_0_0t5
private theorem n2834_0_0j6 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2834_0_0v (fun _ => activeSpan124) n2834_0_0t6
private theorem n2834_0_0j7 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2834_0_0v (by simp) n2834_0_0t7
private theorem n2834_0_0j8 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2834_0_0v (by simp) n2834_0_0t8
private theorem n2834_0_0j9 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2834_0_0v (by simp) n2834_0_0t9
private theorem n2834_0_0j4 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2834_valid endpointValue2835_valid endpointPass2834_4
private theorem n2834_0_0j10 : SpanFeatureComponent (atomOwner ⟨2834,by decide⟩) 124 (⟨2044841,3276800,by decide,by decide⟩ : ℚ) (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2834_valid endpointValue2835_valid endpointPass2834_10
theorem atomReplay2834 : Numerics.SpanFeatureBounds (atomOwner ⟨2834,by decide⟩) (atomSpan ⟨2834,by decide⟩) (atomLeft ⟨2834,by decide⟩) (atomRight ⟨2834,by decide⟩) := by
  have hs : atomSpan ⟨2834,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2834,by decide⟩ = (⟨2044841,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2834,by decide⟩ = (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2834_0_0j0
  · exact n2834_0_0j1
  · exact n2834_0_0j2
  · exact n2834_0_0j3
  · exact n2834_0_0j4
  · exact n2834_0_0j5
  · exact n2834_0_0j6
  · exact n2834_0_0j7
  · exact n2834_0_0j8
  · exact n2834_0_0j9
  · exact n2834_0_0j10
private theorem n2835_0_0j0 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2835_0_0v (by simp) n2835_0_0t0
private theorem n2835_0_0j1 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2835_0_0v (by simp) n2835_0_0t1
private theorem n2835_0_0j2 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2835_0_0v (by simp) n2835_0_0t2
private theorem n2835_0_0j3 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2835_0_0v (by simp) n2835_0_0t3
private theorem n2835_0_0j5 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2835_0_0v (by simp) n2835_0_0t5
private theorem n2835_0_0j6 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2835_0_0v (fun _ => activeSpan124) n2835_0_0t6
private theorem n2835_0_0j7 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2835_0_0v (by simp) n2835_0_0t7
private theorem n2835_0_0j8 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2835_0_0v (by simp) n2835_0_0t8
private theorem n2835_0_0j9 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2835_0_0v (by simp) n2835_0_0t9
private theorem n2835_0_0j4 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2835_valid endpointValue2836_valid endpointPass2835_4
private theorem n2835_0_0j10 : SpanFeatureComponent (atomOwner ⟨2835,by decide⟩) 124 (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2835_valid endpointValue2836_valid endpointPass2835_10
theorem atomReplay2835 : Numerics.SpanFeatureBounds (atomOwner ⟨2835,by decide⟩) (atomSpan ⟨2835,by decide⟩) (atomLeft ⟨2835,by decide⟩) (atomRight ⟨2835,by decide⟩) := by
  have hs : atomSpan ⟨2835,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2835,by decide⟩ = (⟨1130729567,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2835,by decide⟩ = (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2835_0_0j0
  · exact n2835_0_0j1
  · exact n2835_0_0j2
  · exact n2835_0_0j3
  · exact n2835_0_0j4
  · exact n2835_0_0j5
  · exact n2835_0_0j6
  · exact n2835_0_0j7
  · exact n2835_0_0j8
  · exact n2835_0_0j9
  · exact n2835_0_0j10
private theorem n2836_0_0j0 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2836_0_0v (by simp) n2836_0_0t0
private theorem n2836_0_0j1 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2836_0_0v (by simp) n2836_0_0t1
private theorem n2836_0_0j2 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2836_0_0v (by simp) n2836_0_0t2
private theorem n2836_0_0j3 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2836_0_0v (by simp) n2836_0_0t3
private theorem n2836_0_0j5 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2836_0_0v (by simp) n2836_0_0t5
private theorem n2836_0_0j6 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2836_0_0v (fun _ => activeSpan124) n2836_0_0t6
private theorem n2836_0_0j7 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2836_0_0v (by simp) n2836_0_0t7
private theorem n2836_0_0j8 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2836_0_0v (by simp) n2836_0_0t8
private theorem n2836_0_0j9 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2836_0_0v (by simp) n2836_0_0t9
private theorem n2836_0_0j4 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2836_valid endpointValue2837_valid endpointPass2836_4
private theorem n2836_0_0j10 : SpanFeatureComponent (atomOwner ⟨2836,by decide⟩) 124 (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2836_valid endpointValue2837_valid endpointPass2836_10
theorem atomReplay2836 : Numerics.SpanFeatureBounds (atomOwner ⟨2836,by decide⟩) (atomSpan ⟨2836,by decide⟩) (atomLeft ⟨2836,by decide⟩) (atomRight ⟨2836,by decide⟩) := by
  have hs : atomSpan ⟨2836,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2836,by decide⟩ = (⟨3533574419,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2836,by decide⟩ = (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2836_0_0j0
  · exact n2836_0_0j1
  · exact n2836_0_0j2
  · exact n2836_0_0j3
  · exact n2836_0_0j4
  · exact n2836_0_0j5
  · exact n2836_0_0j6
  · exact n2836_0_0j7
  · exact n2836_0_0j8
  · exact n2836_0_0j9
  · exact n2836_0_0j10
private theorem n2837_0_0j0 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2837_0_0v (by simp) n2837_0_0t0
private theorem n2837_0_0j1 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2837_0_0v (by simp) n2837_0_0t1
private theorem n2837_0_0j2 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2837_0_0v (by simp) n2837_0_0t2
private theorem n2837_0_0j3 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2837_0_0v (by simp) n2837_0_0t3
private theorem n2837_0_0j5 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2837_0_0v (by simp) n2837_0_0t5
private theorem n2837_0_0j6 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2837_0_0v (fun _ => activeSpan124) n2837_0_0t6
private theorem n2837_0_0j7 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2837_0_0v (by simp) n2837_0_0t7
private theorem n2837_0_0j8 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2837_0_0v (by simp) n2837_0_0t8
private theorem n2837_0_0j9 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2837_0_0v (by simp) n2837_0_0t9
private theorem n2837_0_0j4 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2837_valid endpointValue2838_valid endpointPass2837_4
private theorem n2837_0_0j10 : SpanFeatureComponent (atomOwner ⟨2837,by decide⟩) 124 (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) (⟨88341577,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2837_valid endpointValue2838_valid endpointPass2837_10
theorem atomReplay2837 : Numerics.SpanFeatureBounds (atomOwner ⟨2837,by decide⟩) (atomSpan ⟨2837,by decide⟩) (atomLeft ⟨2837,by decide⟩) (atomRight ⟨2837,by decide⟩) := by
  have hs : atomSpan ⟨2837,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2837,by decide⟩ = (⟨1046998167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2837,by decide⟩ = (⟨88341577,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2837_0_0j0
  · exact n2837_0_0j1
  · exact n2837_0_0j2
  · exact n2837_0_0j3
  · exact n2837_0_0j4
  · exact n2837_0_0j5
  · exact n2837_0_0j6
  · exact n2837_0_0j7
  · exact n2837_0_0j8
  · exact n2837_0_0j9
  · exact n2837_0_0j10
private theorem n2838_0_0j0 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2838_0_0v (by simp) n2838_0_0t0
private theorem n2838_0_0j1 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2838_0_0v (by simp) n2838_0_0t1
private theorem n2838_0_0j2 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2838_0_0v (by simp) n2838_0_0t2
private theorem n2838_0_0j3 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2838_0_0v (by simp) n2838_0_0t3
private theorem n2838_0_0j5 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2838_0_0v (by simp) n2838_0_0t5
private theorem n2838_0_0j6 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2838_0_0v (fun _ => activeSpan124) n2838_0_0t6
private theorem n2838_0_0j7 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2838_0_0v (by simp) n2838_0_0t7
private theorem n2838_0_0j8 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2838_0_0v (by simp) n2838_0_0t8
private theorem n2838_0_0j9 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2838_0_0v (by simp) n2838_0_0t9
private theorem n2838_0_0j4 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2838_valid endpointValue2839_valid endpointPass2838_4
private theorem n2838_0_0j10 : SpanFeatureComponent (atomOwner ⟨2838,by decide⟩) 124 (⟨88341577,141557760,by decide,by decide⟩ : ℚ) (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2838_valid endpointValue2839_valid endpointPass2838_10
theorem atomReplay2838 : Numerics.SpanFeatureBounds (atomOwner ⟨2838,by decide⟩) (atomSpan ⟨2838,by decide⟩) (atomLeft ⟨2838,by decide⟩) (atomRight ⟨2838,by decide⟩) := by
  have hs : atomSpan ⟨2838,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2838,by decide⟩ = (⟨88341577,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2838,by decide⟩ = (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2838_0_0j0
  · exact n2838_0_0j1
  · exact n2838_0_0j2
  · exact n2838_0_0j3
  · exact n2838_0_0j4
  · exact n2838_0_0j5
  · exact n2838_0_0j6
  · exact n2838_0_0j7
  · exact n2838_0_0j8
  · exact n2838_0_0j9
  · exact n2838_0_0j10
private theorem n2839_0_0j0 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2839_0_0v (by simp) n2839_0_0t0
private theorem n2839_0_0j1 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2839_0_0v (by simp) n2839_0_0t1
private theorem n2839_0_0j2 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2839_0_0v (by simp) n2839_0_0t2
private theorem n2839_0_0j3 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2839_0_0v (by simp) n2839_0_0t3
private theorem n2839_0_0j5 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2839_0_0v (by simp) n2839_0_0t5
private theorem n2839_0_0j6 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2839_0_0v (fun _ => activeSpan124) n2839_0_0t6
private theorem n2839_0_0j7 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2839_0_0v (by simp) n2839_0_0t7
private theorem n2839_0_0j8 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2839_0_0v (by simp) n2839_0_0t8
private theorem n2839_0_0j9 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2839_0_0v (by simp) n2839_0_0t9
private theorem n2839_0_0j4 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2839_valid endpointValue2840_valid endpointPass2839_4
private theorem n2839_0_0j10 : SpanFeatureComponent (atomOwner ⟨2839,by decide⟩) 124 (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) (⟨5235187,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2839_valid endpointValue2840_valid endpointPass2839_10
theorem atomReplay2839 : Numerics.SpanFeatureBounds (atomOwner ⟨2839,by decide⟩) (atomSpan ⟨2839,by decide⟩) (atomLeft ⟨2839,by decide⟩) (atomRight ⟨2839,by decide⟩) := by
  have hs : atomSpan ⟨2839,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2839,by decide⟩ = (⟨28269657739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2839,by decide⟩ = (⟨5235187,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2839_0_0j0
  · exact n2839_0_0j1
  · exact n2839_0_0j2
  · exact n2839_0_0j3
  · exact n2839_0_0j4
  · exact n2839_0_0j5
  · exact n2839_0_0j6
  · exact n2839_0_0j7
  · exact n2839_0_0j8
  · exact n2839_0_0j9
  · exact n2839_0_0j10
private theorem n2840_0_0j0 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2840_0_0v (by simp) n2840_0_0t0
private theorem n2840_0_0j1 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2840_0_0v (by simp) n2840_0_0t1
private theorem n2840_0_0j2 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2840_0_0v (by simp) n2840_0_0t2
private theorem n2840_0_0j3 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2840_0_0v (by simp) n2840_0_0t3
private theorem n2840_0_0j5 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2840_0_0v (by simp) n2840_0_0t5
private theorem n2840_0_0j6 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2840_0_0v (fun _ => activeSpan124) n2840_0_0t6
private theorem n2840_0_0j7 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2840_0_0v (by simp) n2840_0_0t7
private theorem n2840_0_0j8 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2840_0_0v (by simp) n2840_0_0t8
private theorem n2840_0_0j9 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2840_0_0v (by simp) n2840_0_0t9
private theorem n2840_0_0j4 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2840_valid endpointValue2841_valid endpointPass2840_4
private theorem n2840_0_0j10 : SpanFeatureComponent (atomOwner ⟨2840,by decide⟩) 124 (⟨5235187,8388608,by decide,by decide⟩ : ℚ) (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2840_valid endpointValue2841_valid endpointPass2840_10
theorem atomReplay2840 : Numerics.SpanFeatureBounds (atomOwner ⟨2840,by decide⟩) (atomSpan ⟨2840,by decide⟩) (atomLeft ⟨2840,by decide⟩) (atomRight ⟨2840,by decide⟩) := by
  have hs : atomSpan ⟨2840,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2840,by decide⟩ = (⟨5235187,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2840,by decide⟩ = (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2840_0_0j0
  · exact n2840_0_0j1
  · exact n2840_0_0j2
  · exact n2840_0_0j3
  · exact n2840_0_0j4
  · exact n2840_0_0j5
  · exact n2840_0_0j6
  · exact n2840_0_0j7
  · exact n2840_0_0j8
  · exact n2840_0_0j9
  · exact n2840_0_0j10
private theorem n2841_0_0j0 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2841_0_0v (by simp) n2841_0_0t0
private theorem n2841_0_0j1 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2841_0_0v (by simp) n2841_0_0t1
private theorem n2841_0_0j2 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2841_0_0v (by simp) n2841_0_0t2
private theorem n2841_0_0j3 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2841_0_0v (by simp) n2841_0_0t3
private theorem n2841_0_0j5 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2841_0_0v (by simp) n2841_0_0t5
private theorem n2841_0_0j6 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2841_0_0v (fun _ => activeSpan124) n2841_0_0t6
private theorem n2841_0_0j7 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2841_0_0v (by simp) n2841_0_0t7
private theorem n2841_0_0j8 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2841_0_0v (by simp) n2841_0_0t8
private theorem n2841_0_0j9 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2841_0_0v (by simp) n2841_0_0t9
private theorem n2841_0_0j4 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2841_valid endpointValue2842_valid endpointPass2841_4
private theorem n2841_0_0j10 : SpanFeatureComponent (atomOwner ⟨2841,by decide⟩) 124 (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) (⟨6902029,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2841_valid endpointValue2842_valid endpointPass2841_10
theorem atomReplay2841 : Numerics.SpanFeatureBounds (atomOwner ⟨2841,by decide⟩) (atomSpan ⟨2841,by decide⟩) (atomLeft ⟨2841,by decide⟩) (atomRight ⟨2841,by decide⟩) := by
  have hs : atomSpan ⟨2841,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2841,by decide⟩ = (⟨28270360817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2841,by decide⟩ = (⟨6902029,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2841_0_0j0
  · exact n2841_0_0j1
  · exact n2841_0_0j2
  · exact n2841_0_0j3
  · exact n2841_0_0j4
  · exact n2841_0_0j5
  · exact n2841_0_0j6
  · exact n2841_0_0j7
  · exact n2841_0_0j8
  · exact n2841_0_0j9
  · exact n2841_0_0j10
private theorem n2842_0_0j0 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2842_0_0v (by simp) n2842_0_0t0
private theorem n2842_0_0j1 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2842_0_0v (by simp) n2842_0_0t1
private theorem n2842_0_0j2 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2842_0_0v (by simp) n2842_0_0t2
private theorem n2842_0_0j3 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2842_0_0v (by simp) n2842_0_0t3
private theorem n2842_0_0j5 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2842_0_0v (by simp) n2842_0_0t5
private theorem n2842_0_0j6 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2842_0_0v (fun _ => activeSpan124) n2842_0_0t6
private theorem n2842_0_0j7 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2842_0_0v (by simp) n2842_0_0t7
private theorem n2842_0_0j8 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2842_0_0v (by simp) n2842_0_0t8
private theorem n2842_0_0j9 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2842_0_0v (by simp) n2842_0_0t9
private theorem n2842_0_0j4 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2842_valid endpointValue2843_valid endpointPass2842_4
private theorem n2842_0_0j10 : SpanFeatureComponent (atomOwner ⟨2842,by decide⟩) 124 (⟨6902029,11059200,by decide,by decide⟩ : ℚ) (⟨209415257,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2842_valid endpointValue2843_valid endpointPass2842_10
theorem atomReplay2842 : Numerics.SpanFeatureBounds (atomOwner ⟨2842,by decide⟩) (atomSpan ⟨2842,by decide⟩) (atomLeft ⟨2842,by decide⟩) (atomRight ⟨2842,by decide⟩) := by
  have hs : atomSpan ⟨2842,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2842,by decide⟩ = (⟨6902029,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2842,by decide⟩ = (⟨209415257,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2842_0_0j0
  · exact n2842_0_0j1
  · exact n2842_0_0j2
  · exact n2842_0_0j3
  · exact n2842_0_0j4
  · exact n2842_0_0j5
  · exact n2842_0_0j6
  · exact n2842_0_0j7
  · exact n2842_0_0j8
  · exact n2842_0_0j9
  · exact n2842_0_0j10
private theorem n2843_0_0j0 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2843_0_0v (by simp) n2843_0_0t0
private theorem n2843_0_0j1 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2843_0_0v (by simp) n2843_0_0t1
private theorem n2843_0_0j2 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2843_0_0v (by simp) n2843_0_0t2
private theorem n2843_0_0j3 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2843_0_0v (by simp) n2843_0_0t3
private theorem n2843_0_0j5 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2843_0_0v (by simp) n2843_0_0t5
private theorem n2843_0_0j6 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2843_0_0v (fun _ => activeSpan124) n2843_0_0t6
private theorem n2843_0_0j7 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2843_0_0v (by simp) n2843_0_0t7
private theorem n2843_0_0j8 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2843_0_0v (by simp) n2843_0_0t8
private theorem n2843_0_0j9 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2843_0_0v (by simp) n2843_0_0t9
private theorem n2843_0_0j4 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2843_valid endpointValue2844_valid endpointPass2843_4
private theorem n2843_0_0j10 : SpanFeatureComponent (atomOwner ⟨2843,by decide⟩) 124 (⟨209415257,335544320,by decide,by decide⟩ : ℚ) (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2843_valid endpointValue2844_valid endpointPass2843_10
theorem atomReplay2843 : Numerics.SpanFeatureBounds (atomOwner ⟨2843,by decide⟩) (atomSpan ⟨2843,by decide⟩) (atomLeft ⟨2843,by decide⟩) (atomRight ⟨2843,by decide⟩) := by
  have hs : atomSpan ⟨2843,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2843,by decide⟩ = (⟨209415257,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2843,by decide⟩ = (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2843_0_0j0
  · exact n2843_0_0j1
  · exact n2843_0_0j2
  · exact n2843_0_0j3
  · exact n2843_0_0j4
  · exact n2843_0_0j5
  · exact n2843_0_0j6
  · exact n2843_0_0j7
  · exact n2843_0_0j8
  · exact n2843_0_0j9
  · exact n2843_0_0j10
private theorem n2844_0_0j0 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2844_0_0v (by simp) n2844_0_0t0
private theorem n2844_0_0j1 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2844_0_0v (by simp) n2844_0_0t1
private theorem n2844_0_0j2 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2844_0_0v (by simp) n2844_0_0t2
private theorem n2844_0_0j3 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2844_0_0v (by simp) n2844_0_0t3
private theorem n2844_0_0j5 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2844_0_0v (by simp) n2844_0_0t5
private theorem n2844_0_0j6 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2844_0_0v (fun _ => activeSpan124) n2844_0_0t6
private theorem n2844_0_0j7 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2844_0_0v (by simp) n2844_0_0t7
private theorem n2844_0_0j8 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2844_0_0v (by simp) n2844_0_0t8
private theorem n2844_0_0j9 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2844_0_0v (by simp) n2844_0_0t9
private theorem n2844_0_0j4 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2844_valid endpointValue2845_valid endpointPass2844_4
private theorem n2844_0_0j10 : SpanFeatureComponent (atomOwner ⟨2844,by decide⟩) 124 (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2844_valid endpointValue2845_valid endpointPass2844_10
theorem atomReplay2844 : Numerics.SpanFeatureBounds (atomOwner ⟨2844,by decide⟩) (atomSpan ⟨2844,by decide⟩) (atomLeft ⟨2844,by decide⟩) (atomRight ⟨2844,by decide⟩) := by
  have hs : atomSpan ⟨2844,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2844,by decide⟩ = (⟨3533925943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2844,by decide⟩ = (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2844_0_0j0
  · exact n2844_0_0j1
  · exact n2844_0_0j2
  · exact n2844_0_0j3
  · exact n2844_0_0j4
  · exact n2844_0_0j5
  · exact n2844_0_0j6
  · exact n2844_0_0j7
  · exact n2844_0_0j8
  · exact n2844_0_0j9
  · exact n2844_0_0j10
private theorem n2845_0_0j0 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2845_0_0v (by simp) n2845_0_0t0
private theorem n2845_0_0j1 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2845_0_0v (by simp) n2845_0_0t1
private theorem n2845_0_0j2 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2845_0_0v (by simp) n2845_0_0t2
private theorem n2845_0_0j3 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2845_0_0v (by simp) n2845_0_0t3
private theorem n2845_0_0j5 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2845_0_0v (by simp) n2845_0_0t5
private theorem n2845_0_0j6 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2845_0_0v (fun _ => activeSpan124) n2845_0_0t6
private theorem n2845_0_0j7 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2845_0_0v (by simp) n2845_0_0t7
private theorem n2845_0_0j8 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2845_0_0v (by simp) n2845_0_0t8
private theorem n2845_0_0j9 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2845_0_0v (by simp) n2845_0_0t9
private theorem n2845_0_0j4 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2845_valid endpointValue2846_valid endpointPass2845_4
private theorem n2845_0_0j10 : SpanFeatureComponent (atomOwner ⟨2845,by decide⟩) 124 (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) (⟨16361169,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2845_valid endpointValue2846_valid endpointPass2845_10
theorem atomReplay2845 : Numerics.SpanFeatureBounds (atomOwner ⟨2845,by decide⟩) (atomSpan ⟨2845,by decide⟩) (atomLeft ⟨2845,by decide⟩) (atomRight ⟨2845,by decide⟩) := by
  have hs : atomSpan ⟨2845,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2845,by decide⟩ = (⟨1130870173,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2845,by decide⟩ = (⟨16361169,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2845_0_0j0
  · exact n2845_0_0j1
  · exact n2845_0_0j2
  · exact n2845_0_0j3
  · exact n2845_0_0j4
  · exact n2845_0_0j5
  · exact n2845_0_0j6
  · exact n2845_0_0j7
  · exact n2845_0_0j8
  · exact n2845_0_0j9
  · exact n2845_0_0j10
private theorem n2846_0_0j0 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2846_0_0v (by simp) n2846_0_0t0
private theorem n2846_0_0j1 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2846_0_0v (by simp) n2846_0_0t1
private theorem n2846_0_0j2 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2846_0_0v (by simp) n2846_0_0t2
private theorem n2846_0_0j3 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2846_0_0v (by simp) n2846_0_0t3
private theorem n2846_0_0j5 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2846_0_0v (by simp) n2846_0_0t5
private theorem n2846_0_0j6 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2846_0_0v (fun _ => activeSpan124) n2846_0_0t6
private theorem n2846_0_0j7 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2846_0_0v (by simp) n2846_0_0t7
private theorem n2846_0_0j8 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2846_0_0v (by simp) n2846_0_0t8
private theorem n2846_0_0j9 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2846_0_0v (by simp) n2846_0_0t9
private theorem n2846_0_0j4 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2846_valid endpointValue2847_valid endpointPass2846_4
private theorem n2846_0_0j10 : SpanFeatureComponent (atomOwner ⟨2846,by decide⟩) 124 (⟨16361169,26214400,by decide,by decide⟩ : ℚ) (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2846_valid endpointValue2847_valid endpointPass2846_10
theorem atomReplay2846 : Numerics.SpanFeatureBounds (atomOwner ⟨2846,by decide⟩) (atomSpan ⟨2846,by decide⟩) (atomLeft ⟨2846,by decide⟩) (atomRight ⟨2846,by decide⟩) := by
  have hs : atomSpan ⟨2846,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2846,by decide⟩ = (⟨16361169,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2846,by decide⟩ = (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2846_0_0j0
  · exact n2846_0_0j1
  · exact n2846_0_0j2
  · exact n2846_0_0j3
  · exact n2846_0_0j4
  · exact n2846_0_0j5
  · exact n2846_0_0j6
  · exact n2846_0_0j7
  · exact n2846_0_0j8
  · exact n2846_0_0j9
  · exact n2846_0_0j10
private theorem n2847_0_0j0 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2847_0_0v (by simp) n2847_0_0t0
private theorem n2847_0_0j1 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2847_0_0v (by simp) n2847_0_0t1
private theorem n2847_0_0j2 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2847_0_0v (by simp) n2847_0_0t2
private theorem n2847_0_0j3 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2847_0_0v (by simp) n2847_0_0t3
private theorem n2847_0_0j5 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2847_0_0v (by simp) n2847_0_0t5
private theorem n2847_0_0j6 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2847_0_0v (fun _ => activeSpan124) n2847_0_0t6
private theorem n2847_0_0j7 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2847_0_0v (by simp) n2847_0_0t7
private theorem n2847_0_0j8 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2847_0_0v (by simp) n2847_0_0t8
private theorem n2847_0_0j9 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2847_0_0v (by simp) n2847_0_0t9
private theorem n2847_0_0j4 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2847_valid endpointValue2848_valid endpointPass2847_4
private theorem n2847_0_0j10 : SpanFeatureComponent (atomOwner ⟨2847,by decide⟩) 124 (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) (⟨141363941,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2847_valid endpointValue2848_valid endpointPass2847_10
theorem atomReplay2847 : Numerics.SpanFeatureBounds (atomOwner ⟨2847,by decide⟩) (atomSpan ⟨2847,by decide⟩) (atomLeft ⟨2847,by decide⟩) (atomRight ⟨2847,by decide⟩) := by
  have hs : atomSpan ⟨2847,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2847,by decide⟩ = (⟨28272444659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2847,by decide⟩ = (⟨141363941,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2847_0_0j0
  · exact n2847_0_0j1
  · exact n2847_0_0j2
  · exact n2847_0_0j3
  · exact n2847_0_0j4
  · exact n2847_0_0j5
  · exact n2847_0_0j6
  · exact n2847_0_0j7
  · exact n2847_0_0j8
  · exact n2847_0_0j9
  · exact n2847_0_0j10

theorem replayPart88 : CoversIndices AtomReplayed 2816 2848 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2816 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2816
  · intro h
    exact atomReplay2817
  · intro h
    exact atomReplay2818
  · intro h
    exact atomReplay2819
  · intro h
    exact atomReplay2820
  · intro h
    exact atomReplay2821
  · intro h
    exact atomReplay2822
  · intro h
    exact atomReplay2823
  · intro h
    exact atomReplay2824
  · intro h
    exact atomReplay2825
  · intro h
    exact atomReplay2826
  · intro h
    exact atomReplay2827
  · intro h
    exact atomReplay2828
  · intro h
    exact atomReplay2829
  · intro h
    exact atomReplay2830
  · intro h
    exact atomReplay2831
  · intro h
    exact atomReplay2832
  · intro h
    exact atomReplay2833
  · intro h
    exact atomReplay2834
  · intro h
    exact atomReplay2835
  · intro h
    exact atomReplay2836
  · intro h
    exact atomReplay2837
  · intro h
    exact atomReplay2838
  · intro h
    exact atomReplay2839
  · intro h
    exact atomReplay2840
  · intro h
    exact atomReplay2841
  · intro h
    exact atomReplay2842
  · intro h
    exact atomReplay2843
  · intro h
    exact atomReplay2844
  · intro h
    exact atomReplay2845
  · intro h
    exact atomReplay2846
  · intro h
    exact atomReplay2847
end Frankl.CertificateFeature
