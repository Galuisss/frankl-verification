import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part349
import Frankl.CertificateFeatureReplay.Part347
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
import Frankl.CertificateDerivativeRegions.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11168_0_0j0 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11168_0_0v (by simp) n11168_0_0t0
private theorem n11168_0_0j1 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11168_0_0v (by simp) n11168_0_0t1
private theorem n11168_0_0j2 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11168_0_0v (by simp) n11168_0_0t2
private theorem n11168_0_0j3 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11168_0_0v (by simp) n11168_0_0t3
private theorem n11168_0_0j5 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11168_0_0v (by simp) n11168_0_0t5
private theorem n11168_0_0j6 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11168_0_0v (fun _ => activeSpan138) n11168_0_0t6
private theorem n11168_0_0j7 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11168_0_0v (by simp) n11168_0_0t7
private theorem n11168_0_0j8 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11168_0_0v (by simp) n11168_0_0t8
private theorem n11168_0_0j9 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11168_0_0v (by simp) n11168_0_0t9
private theorem n11168_0_0j4 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11168_valid endpointValue11169_valid endpointPass11168_4
private theorem n11168_0_0j10 : SpanFeatureComponent (atomOwner ⟨11168,by decide⟩) 138 (⟨491666239,707788800,by decide,by decide⟩ : ℚ) (⟨2276301,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11168_valid endpointValue11169_valid endpointPass11168_10
theorem atomReplay11168 : Numerics.SpanFeatureBounds (atomOwner ⟨11168,by decide⟩) (atomSpan ⟨11168,by decide⟩) (atomLeft ⟨11168,by decide⟩) (atomRight ⟨11168,by decide⟩) := by
  have hs : atomSpan ⟨11168,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11168,by decide⟩ = (⟨491666239,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11168,by decide⟩ = (⟨2276301,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11168_0_0j0
  · exact n11168_0_0j1
  · exact n11168_0_0j2
  · exact n11168_0_0j3
  · exact n11168_0_0j4
  · exact n11168_0_0j5
  · exact n11168_0_0j6
  · exact n11168_0_0j7
  · exact n11168_0_0j8
  · exact n11168_0_0j9
  · exact n11168_0_0j10
private theorem n11169_0_0j0 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11169_0_0v (by simp) n11169_0_0t0
private theorem n11169_0_0j1 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11169_0_0v (by simp) n11169_0_0t1
private theorem n11169_0_0j2 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11169_0_0v (by simp) n11169_0_0t2
private theorem n11169_0_0j3 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11169_0_0v (by simp) n11169_0_0t3
private theorem n11169_0_0j5 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11169_0_0v (by simp) n11169_0_0t5
private theorem n11169_0_0j6 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11169_0_0v (fun _ => activeSpan138) n11169_0_0t6
private theorem n11169_0_0j7 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11169_0_0v (by simp) n11169_0_0t7
private theorem n11169_0_0j8 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11169_0_0v (by simp) n11169_0_0t8
private theorem n11169_0_0j9 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11169_0_0v (by simp) n11169_0_0t9
private theorem n11169_0_0j4 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11169_valid endpointValue11170_valid endpointPass11169_4
private theorem n11169_0_0j10 : SpanFeatureComponent (atomOwner ⟨11169,by decide⟩) 138 (⟨2276301,3276800,by decide,by decide⟩ : ℚ) (⟨491695397,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11169_valid endpointValue11170_valid endpointPass11169_10
theorem atomReplay11169 : Numerics.SpanFeatureBounds (atomOwner ⟨11169,by decide⟩) (atomSpan ⟨11169,by decide⟩) (atomLeft ⟨11169,by decide⟩) (atomRight ⟨11169,by decide⟩) := by
  have hs : atomSpan ⟨11169,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11169,by decide⟩ = (⟨2276301,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11169,by decide⟩ = (⟨491695397,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11169_0_0j0
  · exact n11169_0_0j1
  · exact n11169_0_0j2
  · exact n11169_0_0j3
  · exact n11169_0_0j4
  · exact n11169_0_0j5
  · exact n11169_0_0j6
  · exact n11169_0_0j7
  · exact n11169_0_0j8
  · exact n11169_0_0j9
  · exact n11169_0_0j10
private theorem n11170_0_0j0 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11170_0_0v (by simp) n11170_0_0t0
private theorem n11170_0_0j1 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11170_0_0v (by simp) n11170_0_0t1
private theorem n11170_0_0j2 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11170_0_0v (by simp) n11170_0_0t2
private theorem n11170_0_0j3 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11170_0_0v (by simp) n11170_0_0t3
private theorem n11170_0_0j5 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11170_0_0v (by simp) n11170_0_0t5
private theorem n11170_0_0j6 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11170_0_0v (fun _ => activeSpan138) n11170_0_0t6
private theorem n11170_0_0j7 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11170_0_0v (by simp) n11170_0_0t7
private theorem n11170_0_0j8 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11170_0_0v (by simp) n11170_0_0t8
private theorem n11170_0_0j9 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11170_0_0v (by simp) n11170_0_0t9
private theorem n11170_0_0j4 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11170_valid endpointValue11171_valid endpointPass11170_4
private theorem n11170_0_0j10 : SpanFeatureComponent (atomOwner ⟨11170,by decide⟩) 138 (⟨491695397,707788800,by decide,by decide⟩ : ℚ) (⟨7682959,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11170_valid endpointValue11171_valid endpointPass11170_10
theorem atomReplay11170 : Numerics.SpanFeatureBounds (atomOwner ⟨11170,by decide⟩) (atomSpan ⟨11170,by decide⟩) (atomLeft ⟨11170,by decide⟩) (atomRight ⟨11170,by decide⟩) := by
  have hs : atomSpan ⟨11170,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11170,by decide⟩ = (⟨491695397,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11170,by decide⟩ = (⟨7682959,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11170_0_0j0
  · exact n11170_0_0j1
  · exact n11170_0_0j2
  · exact n11170_0_0j3
  · exact n11170_0_0j4
  · exact n11170_0_0j5
  · exact n11170_0_0j6
  · exact n11170_0_0j7
  · exact n11170_0_0j8
  · exact n11170_0_0j9
  · exact n11170_0_0j10
private theorem n11171_0_0j0 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11171_0_0v (by simp) n11171_0_0t0
private theorem n11171_0_0j1 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11171_0_0v (by simp) n11171_0_0t1
private theorem n11171_0_0j2 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11171_0_0v (by simp) n11171_0_0t2
private theorem n11171_0_0j3 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11171_0_0v (by simp) n11171_0_0t3
private theorem n11171_0_0j5 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11171_0_0v (by simp) n11171_0_0t5
private theorem n11171_0_0j6 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11171_0_0v (fun _ => activeSpan138) n11171_0_0t6
private theorem n11171_0_0j7 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11171_0_0v (by simp) n11171_0_0t7
private theorem n11171_0_0j8 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11171_0_0v (by simp) n11171_0_0t8
private theorem n11171_0_0j9 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11171_0_0v (by simp) n11171_0_0t9
private theorem n11171_0_0j4 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11171_valid endpointValue11172_valid endpointPass11171_4
private theorem n11171_0_0j10 : SpanFeatureComponent (atomOwner ⟨11171,by decide⟩) 138 (⟨7682959,11059200,by decide,by decide⟩ : ℚ) (⟨18211961,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11171_valid endpointValue11172_valid endpointPass11171_10
theorem atomReplay11171 : Numerics.SpanFeatureBounds (atomOwner ⟨11171,by decide⟩) (atomSpan ⟨11171,by decide⟩) (atomLeft ⟨11171,by decide⟩) (atomRight ⟨11171,by decide⟩) := by
  have hs : atomSpan ⟨11171,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11171,by decide⟩ = (⟨7682959,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11171,by decide⟩ = (⟨18211961,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11171_0_0j0
  · exact n11171_0_0j1
  · exact n11171_0_0j2
  · exact n11171_0_0j3
  · exact n11171_0_0j4
  · exact n11171_0_0j5
  · exact n11171_0_0j6
  · exact n11171_0_0j7
  · exact n11171_0_0j8
  · exact n11171_0_0j9
  · exact n11171_0_0j10
private theorem n11172_0_0j0 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11172_0_0v (by simp) n11172_0_0t0
private theorem n11172_0_0j1 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11172_0_0v (by simp) n11172_0_0t1
private theorem n11172_0_0j2 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11172_0_0v (by simp) n11172_0_0t2
private theorem n11172_0_0j3 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11172_0_0v (by simp) n11172_0_0t3
private theorem n11172_0_0j5 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11172_0_0v (by simp) n11172_0_0t5
private theorem n11172_0_0j6 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11172_0_0v (fun _ => activeSpan138) n11172_0_0t6
private theorem n11172_0_0j7 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11172_0_0v (by simp) n11172_0_0t7
private theorem n11172_0_0j8 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11172_0_0v (by simp) n11172_0_0t8
private theorem n11172_0_0j9 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11172_0_0v (by simp) n11172_0_0t9
private theorem n11172_0_0j4 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11172_valid endpointValue11173_valid endpointPass11172_4
private theorem n11172_0_0j10 : SpanFeatureComponent (atomOwner ⟨11172,by decide⟩) 138 (⟨18211961,26214400,by decide,by decide⟩ : ℚ) (⟨61467013,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11172_valid endpointValue11173_valid endpointPass11172_10
theorem atomReplay11172 : Numerics.SpanFeatureBounds (atomOwner ⟨11172,by decide⟩) (atomSpan ⟨11172,by decide⟩) (atomLeft ⟨11172,by decide⟩) (atomRight ⟨11172,by decide⟩) := by
  have hs : atomSpan ⟨11172,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11172,by decide⟩ = (⟨18211961,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11172,by decide⟩ = (⟨61467013,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11172_0_0j0
  · exact n11172_0_0j1
  · exact n11172_0_0j2
  · exact n11172_0_0j3
  · exact n11172_0_0j4
  · exact n11172_0_0j5
  · exact n11172_0_0j6
  · exact n11172_0_0j7
  · exact n11172_0_0j8
  · exact n11172_0_0j9
  · exact n11172_0_0j10
private theorem n11173_0_0j0 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11173_0_0v (by simp) n11173_0_0t0
private theorem n11173_0_0j1 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11173_0_0v (by simp) n11173_0_0t1
private theorem n11173_0_0j2 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11173_0_0v (by simp) n11173_0_0t2
private theorem n11173_0_0j3 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11173_0_0v (by simp) n11173_0_0t3
private theorem n11173_0_0j5 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11173_0_0v (by simp) n11173_0_0t5
private theorem n11173_0_0j6 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11173_0_0v (fun _ => activeSpan138) n11173_0_0t6
private theorem n11173_0_0j7 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11173_0_0v (by simp) n11173_0_0t7
private theorem n11173_0_0j8 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11173_0_0v (by simp) n11173_0_0t8
private theorem n11173_0_0j9 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11173_0_0v (by simp) n11173_0_0t9
private theorem n11173_0_0j4 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11173_valid endpointValue11174_valid endpointPass11173_4
private theorem n11173_0_0j10 : SpanFeatureComponent (atomOwner ⟨11173,by decide⟩) 138 (⟨61467013,88473600,by decide,by decide⟩ : ℚ) (⟨491748841,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11173_valid endpointValue11174_valid endpointPass11173_10
theorem atomReplay11173 : Numerics.SpanFeatureBounds (atomOwner ⟨11173,by decide⟩) (atomSpan ⟨11173,by decide⟩) (atomLeft ⟨11173,by decide⟩) (atomRight ⟨11173,by decide⟩) := by
  have hs : atomSpan ⟨11173,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11173,by decide⟩ = (⟨61467013,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11173,by decide⟩ = (⟨491748841,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11173_0_0j0
  · exact n11173_0_0j1
  · exact n11173_0_0j2
  · exact n11173_0_0j3
  · exact n11173_0_0j4
  · exact n11173_0_0j5
  · exact n11173_0_0j6
  · exact n11173_0_0j7
  · exact n11173_0_0j8
  · exact n11173_0_0j9
  · exact n11173_0_0j10
private theorem n11174_0_0j0 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11174_0_0v (by simp) n11174_0_0t0
private theorem n11174_0_0j1 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11174_0_0v (by simp) n11174_0_0t1
private theorem n11174_0_0j2 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11174_0_0v (by simp) n11174_0_0t2
private theorem n11174_0_0j3 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11174_0_0v (by simp) n11174_0_0t3
private theorem n11174_0_0j5 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11174_0_0v (by simp) n11174_0_0t5
private theorem n11174_0_0j6 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11174_0_0v (fun _ => activeSpan138) n11174_0_0t6
private theorem n11174_0_0j7 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11174_0_0v (by simp) n11174_0_0t7
private theorem n11174_0_0j8 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11174_0_0v (by simp) n11174_0_0t8
private theorem n11174_0_0j9 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11174_0_0v (by simp) n11174_0_0t9
private theorem n11174_0_0j4 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11174_valid endpointValue11175_valid endpointPass11174_4
private theorem n11174_0_0j10 : SpanFeatureComponent (atomOwner ⟨11174,by decide⟩) 138 (⟨491748841,707788800,by decide,by decide⟩ : ℚ) (⟨35573,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11174_valid endpointValue11175_valid endpointPass11174_10
theorem atomReplay11174 : Numerics.SpanFeatureBounds (atomOwner ⟨11174,by decide⟩) (atomSpan ⟨11174,by decide⟩) (atomLeft ⟨11174,by decide⟩) (atomRight ⟨11174,by decide⟩) := by
  have hs : atomSpan ⟨11174,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11174,by decide⟩ = (⟨491748841,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11174,by decide⟩ = (⟨35573,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11174_0_0j0
  · exact n11174_0_0j1
  · exact n11174_0_0j2
  · exact n11174_0_0j3
  · exact n11174_0_0j4
  · exact n11174_0_0j5
  · exact n11174_0_0j6
  · exact n11174_0_0j7
  · exact n11174_0_0j8
  · exact n11174_0_0j9
  · exact n11174_0_0j10
private theorem n11175_0_0j0 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11175_0_0v (by simp) n11175_0_0t0
private theorem n11175_0_0j1 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11175_0_0v (by simp) n11175_0_0t1
private theorem n11175_0_0j2 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11175_0_0v (by simp) n11175_0_0t2
private theorem n11175_0_0j3 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11175_0_0v (by simp) n11175_0_0t3
private theorem n11175_0_0j5 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11175_0_0v (by simp) n11175_0_0t5
private theorem n11175_0_0j6 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11175_0_0v (fun _ => activeSpan138) n11175_0_0t6
private theorem n11175_0_0j7 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11175_0_0v (by simp) n11175_0_0t7
private theorem n11175_0_0j8 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11175_0_0v (by simp) n11175_0_0t8
private theorem n11175_0_0j9 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11175_0_0v (by simp) n11175_0_0t9
private theorem n11175_0_0j4 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11175_valid endpointValue11176_valid endpointPass11175_4
private theorem n11175_0_0j10 : SpanFeatureComponent (atomOwner ⟨11175,by decide⟩) 138 (⟨35573,51200,by decide,by decide⟩ : ℚ) (⟨491773031,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11175_valid endpointValue11176_valid endpointPass11175_10
theorem atomReplay11175 : Numerics.SpanFeatureBounds (atomOwner ⟨11175,by decide⟩) (atomSpan ⟨11175,by decide⟩) (atomLeft ⟨11175,by decide⟩) (atomRight ⟨11175,by decide⟩) := by
  have hs : atomSpan ⟨11175,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11175,by decide⟩ = (⟨35573,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11175,by decide⟩ = (⟨491773031,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11175_0_0j0
  · exact n11175_0_0j1
  · exact n11175_0_0j2
  · exact n11175_0_0j3
  · exact n11175_0_0j4
  · exact n11175_0_0j5
  · exact n11175_0_0j6
  · exact n11175_0_0j7
  · exact n11175_0_0j8
  · exact n11175_0_0j9
  · exact n11175_0_0j10
private theorem n11176_0_0j0 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11176_0_0v (by simp) n11176_0_0t0
private theorem n11176_0_0j1 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11176_0_0v (by simp) n11176_0_0t1
private theorem n11176_0_0j2 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11176_0_0v (by simp) n11176_0_0t2
private theorem n11176_0_0j3 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11176_0_0v (by simp) n11176_0_0t3
private theorem n11176_0_0j5 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11176_0_0v (by simp) n11176_0_0t5
private theorem n11176_0_0j6 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11176_0_0v (fun _ => activeSpan138) n11176_0_0t6
private theorem n11176_0_0j7 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11176_0_0v (by simp) n11176_0_0t7
private theorem n11176_0_0j8 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11176_0_0v (by simp) n11176_0_0t8
private theorem n11176_0_0j9 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11176_0_0v (by simp) n11176_0_0t9
private theorem n11176_0_0j4 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11176_valid endpointValue11177_valid endpointPass11176_4
private theorem n11176_0_0j10 : SpanFeatureComponent (atomOwner ⟨11176,by decide⟩) 138 (⟨491773031,707788800,by decide,by decide⟩ : ℚ) (⟨61473059,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11176_valid endpointValue11177_valid endpointPass11176_10
theorem atomReplay11176 : Numerics.SpanFeatureBounds (atomOwner ⟨11176,by decide⟩) (atomSpan ⟨11176,by decide⟩) (atomLeft ⟨11176,by decide⟩) (atomRight ⟨11176,by decide⟩) := by
  have hs : atomSpan ⟨11176,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11176,by decide⟩ = (⟨491773031,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11176,by decide⟩ = (⟨61473059,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11176_0_0j0
  · exact n11176_0_0j1
  · exact n11176_0_0j2
  · exact n11176_0_0j3
  · exact n11176_0_0j4
  · exact n11176_0_0j5
  · exact n11176_0_0j6
  · exact n11176_0_0j7
  · exact n11176_0_0j8
  · exact n11176_0_0j9
  · exact n11176_0_0j10
private theorem n11177_0_0j0 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11177_0_0v (by simp) n11177_0_0t0
private theorem n11177_0_0j1 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11177_0_0v (by simp) n11177_0_0t1
private theorem n11177_0_0j2 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11177_0_0v (by simp) n11177_0_0t2
private theorem n11177_0_0j3 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11177_0_0v (by simp) n11177_0_0t3
private theorem n11177_0_0j5 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11177_0_0v (by simp) n11177_0_0t5
private theorem n11177_0_0j6 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11177_0_0v (fun _ => activeSpan138) n11177_0_0t6
private theorem n11177_0_0j7 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11177_0_0v (by simp) n11177_0_0t7
private theorem n11177_0_0j8 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11177_0_0v (by simp) n11177_0_0t8
private theorem n11177_0_0j9 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11177_0_0v (by simp) n11177_0_0t9
private theorem n11177_0_0j4 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11177_valid endpointValue11178_valid endpointPass11177_4
private theorem n11177_0_0j10 : SpanFeatureComponent (atomOwner ⟨11177,by decide⟩) 138 (⟨61473059,88473600,by decide,by decide⟩ : ℚ) (⟨18214647,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11177_valid endpointValue11178_valid endpointPass11177_10
theorem atomReplay11177 : Numerics.SpanFeatureBounds (atomOwner ⟨11177,by decide⟩) (atomSpan ⟨11177,by decide⟩) (atomLeft ⟨11177,by decide⟩) (atomRight ⟨11177,by decide⟩) := by
  have hs : atomSpan ⟨11177,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11177,by decide⟩ = (⟨61473059,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11177,by decide⟩ = (⟨18214647,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11177_0_0j0
  · exact n11177_0_0j1
  · exact n11177_0_0j2
  · exact n11177_0_0j3
  · exact n11177_0_0j4
  · exact n11177_0_0j5
  · exact n11177_0_0j6
  · exact n11177_0_0j7
  · exact n11177_0_0j8
  · exact n11177_0_0j9
  · exact n11177_0_0j10
private theorem n11178_0_0j0 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11178_0_0v (by simp) n11178_0_0t0
private theorem n11178_0_0j1 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11178_0_0v (by simp) n11178_0_0t1
private theorem n11178_0_0j2 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11178_0_0v (by simp) n11178_0_0t2
private theorem n11178_0_0j3 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11178_0_0v (by simp) n11178_0_0t3
private theorem n11178_0_0j5 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11178_0_0v (by simp) n11178_0_0t5
private theorem n11178_0_0j6 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11178_0_0v (fun _ => activeSpan138) n11178_0_0t6
private theorem n11178_0_0j7 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11178_0_0v (by simp) n11178_0_0t7
private theorem n11178_0_0j8 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11178_0_0v (by simp) n11178_0_0t8
private theorem n11178_0_0j9 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11178_0_0v (by simp) n11178_0_0t9
private theorem n11178_0_0j4 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11178_valid endpointValue11179_valid endpointPass11178_4
private theorem n11178_0_0j10 : SpanFeatureComponent (atomOwner ⟨11178,by decide⟩) 138 (⟨18214647,26214400,by decide,by decide⟩ : ℚ) (⟨7684469,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11178_valid endpointValue11179_valid endpointPass11178_10
theorem atomReplay11178 : Numerics.SpanFeatureBounds (atomOwner ⟨11178,by decide⟩) (atomSpan ⟨11178,by decide⟩) (atomLeft ⟨11178,by decide⟩) (atomRight ⟨11178,by decide⟩) := by
  have hs : atomSpan ⟨11178,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11178,by decide⟩ = (⟨18214647,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11178,by decide⟩ = (⟨7684469,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11178_0_0j0
  · exact n11178_0_0j1
  · exact n11178_0_0j2
  · exact n11178_0_0j3
  · exact n11178_0_0j4
  · exact n11178_0_0j5
  · exact n11178_0_0j6
  · exact n11178_0_0j7
  · exact n11178_0_0j8
  · exact n11178_0_0j9
  · exact n11178_0_0j10
private theorem n11179_0_0j0 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11179_0_0v (by simp) n11179_0_0t0
private theorem n11179_0_0j1 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11179_0_0v (by simp) n11179_0_0t1
private theorem n11179_0_0j2 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11179_0_0v (by simp) n11179_0_0t2
private theorem n11179_0_0j3 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11179_0_0v (by simp) n11179_0_0t3
private theorem n11179_0_0j5 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11179_0_0v (by simp) n11179_0_0t5
private theorem n11179_0_0j6 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11179_0_0v (fun _ => activeSpan138) n11179_0_0t6
private theorem n11179_0_0j7 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11179_0_0v (by simp) n11179_0_0t7
private theorem n11179_0_0j8 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11179_0_0v (by simp) n11179_0_0t8
private theorem n11179_0_0j9 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11179_0_0v (by simp) n11179_0_0t9
private theorem n11179_0_0j4 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11179_valid endpointValue11180_valid endpointPass11179_4
private theorem n11179_0_0j10 : SpanFeatureComponent (atomOwner ⟨11179,by decide⟩) 138 (⟨7684469,11059200,by decide,by decide⟩ : ℚ) (⟨491816107,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11179_valid endpointValue11180_valid endpointPass11179_10
theorem atomReplay11179 : Numerics.SpanFeatureBounds (atomOwner ⟨11179,by decide⟩) (atomSpan ⟨11179,by decide⟩) (atomLeft ⟨11179,by decide⟩) (atomRight ⟨11179,by decide⟩) := by
  have hs : atomSpan ⟨11179,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11179,by decide⟩ = (⟨7684469,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11179,by decide⟩ = (⟨491816107,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11179_0_0j0
  · exact n11179_0_0j1
  · exact n11179_0_0j2
  · exact n11179_0_0j3
  · exact n11179_0_0j4
  · exact n11179_0_0j5
  · exact n11179_0_0j6
  · exact n11179_0_0j7
  · exact n11179_0_0j8
  · exact n11179_0_0j9
  · exact n11179_0_0j10
private theorem n11180_0_0j0 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11180_0_0v (by simp) n11180_0_0t0
private theorem n11180_0_0j1 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11180_0_0v (by simp) n11180_0_0t1
private theorem n11180_0_0j2 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11180_0_0v (by simp) n11180_0_0t2
private theorem n11180_0_0j3 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11180_0_0v (by simp) n11180_0_0t3
private theorem n11180_0_0j5 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11180_0_0v (by simp) n11180_0_0t5
private theorem n11180_0_0j6 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11180_0_0v (fun _ => activeSpan138) n11180_0_0t6
private theorem n11180_0_0j7 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11180_0_0v (by simp) n11180_0_0t7
private theorem n11180_0_0j8 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11180_0_0v (by simp) n11180_0_0t8
private theorem n11180_0_0j9 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11180_0_0v (by simp) n11180_0_0t9
private theorem n11180_0_0j4 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11180_valid endpointValue11181_valid endpointPass11180_4
private theorem n11180_0_0j10 : SpanFeatureComponent (atomOwner ⟨11180,by decide⟩) 138 (⟨491816107,707788800,by decide,by decide⟩ : ℚ) (⟨2276971,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11180_valid endpointValue11181_valid endpointPass11180_10
theorem atomReplay11180 : Numerics.SpanFeatureBounds (atomOwner ⟨11180,by decide⟩) (atomSpan ⟨11180,by decide⟩) (atomLeft ⟨11180,by decide⟩) (atomRight ⟨11180,by decide⟩) := by
  have hs : atomSpan ⟨11180,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11180,by decide⟩ = (⟨491816107,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11180,by decide⟩ = (⟨2276971,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11180_0_0j0
  · exact n11180_0_0j1
  · exact n11180_0_0j2
  · exact n11180_0_0j3
  · exact n11180_0_0j4
  · exact n11180_0_0j5
  · exact n11180_0_0j6
  · exact n11180_0_0j7
  · exact n11180_0_0j8
  · exact n11180_0_0j9
  · exact n11180_0_0j10
private theorem n11181_0_0j0 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11181_0_0v (by simp) n11181_0_0t0
private theorem n11181_0_0j1 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11181_0_0v (by simp) n11181_0_0t1
private theorem n11181_0_0j2 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11181_0_0v (by simp) n11181_0_0t2
private theorem n11181_0_0j3 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11181_0_0v (by simp) n11181_0_0t3
private theorem n11181_0_0j5 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11181_0_0v (by simp) n11181_0_0t5
private theorem n11181_0_0j6 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11181_0_0v (fun _ => activeSpan138) n11181_0_0t6
private theorem n11181_0_0j7 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11181_0_0v (by simp) n11181_0_0t7
private theorem n11181_0_0j8 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11181_0_0v (by simp) n11181_0_0t8
private theorem n11181_0_0j9 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11181_0_0v (by simp) n11181_0_0t9
private theorem n11181_0_0j4 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11181_valid endpointValue11182_valid endpointPass11181_4
private theorem n11181_0_0j10 : SpanFeatureComponent (atomOwner ⟨11181,by decide⟩) 138 (⟨2276971,3276800,by decide,by decide⟩ : ℚ) (⟨491834897,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11181_valid endpointValue11182_valid endpointPass11181_10
theorem atomReplay11181 : Numerics.SpanFeatureBounds (atomOwner ⟨11181,by decide⟩) (atomSpan ⟨11181,by decide⟩) (atomLeft ⟨11181,by decide⟩) (atomRight ⟨11181,by decide⟩) := by
  have hs : atomSpan ⟨11181,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11181,by decide⟩ = (⟨2276971,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11181,by decide⟩ = (⟨491834897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11181_0_0j0
  · exact n11181_0_0j1
  · exact n11181_0_0j2
  · exact n11181_0_0j3
  · exact n11181_0_0j4
  · exact n11181_0_0j5
  · exact n11181_0_0j6
  · exact n11181_0_0j7
  · exact n11181_0_0j8
  · exact n11181_0_0j9
  · exact n11181_0_0j10
private theorem n11182_0_0j0 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11182_0_0v (by simp) n11182_0_0t0
private theorem n11182_0_0j1 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11182_0_0v (by simp) n11182_0_0t1
private theorem n11182_0_0j2 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11182_0_0v (by simp) n11182_0_0t2
private theorem n11182_0_0j3 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11182_0_0v (by simp) n11182_0_0t3
private theorem n11182_0_0j5 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11182_0_0v (by simp) n11182_0_0t5
private theorem n11182_0_0j6 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11182_0_0v (fun _ => activeSpan138) n11182_0_0t6
private theorem n11182_0_0j7 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11182_0_0v (by simp) n11182_0_0t7
private theorem n11182_0_0j8 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11182_0_0v (by simp) n11182_0_0t8
private theorem n11182_0_0j9 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11182_0_0v (by simp) n11182_0_0t9
private theorem n11182_0_0j4 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11182_valid endpointValue11183_valid endpointPass11182_4
private theorem n11182_0_0j10 : SpanFeatureComponent (atomOwner ⟨11182,by decide⟩) 138 (⟨491834897,707788800,by decide,by decide⟩ : ℚ) (⟨120079,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11182_valid endpointValue11183_valid endpointPass11182_10
theorem atomReplay11182 : Numerics.SpanFeatureBounds (atomOwner ⟨11182,by decide⟩) (atomSpan ⟨11182,by decide⟩) (atomLeft ⟨11182,by decide⟩) (atomRight ⟨11182,by decide⟩) := by
  have hs : atomSpan ⟨11182,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11182,by decide⟩ = (⟨491834897,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11182,by decide⟩ = (⟨120079,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11182_0_0j0
  · exact n11182_0_0j1
  · exact n11182_0_0j2
  · exact n11182_0_0j3
  · exact n11182_0_0j4
  · exact n11182_0_0j5
  · exact n11182_0_0j6
  · exact n11182_0_0j7
  · exact n11182_0_0j8
  · exact n11182_0_0j9
  · exact n11182_0_0j10
private theorem n11183_0_0j0 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11183_0_0v (by simp) n11183_0_0t0
private theorem n11183_0_0j1 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11183_0_0v (by simp) n11183_0_0t1
private theorem n11183_0_0j2 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11183_0_0v (by simp) n11183_0_0t2
private theorem n11183_0_0j3 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11183_0_0v (by simp) n11183_0_0t3
private theorem n11183_0_0j5 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11183_0_0v (by simp) n11183_0_0t5
private theorem n11183_0_0j6 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11183_0_0v (fun _ => activeSpan138) n11183_0_0t6
private theorem n11183_0_0j7 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11183_0_0v (by simp) n11183_0_0t7
private theorem n11183_0_0j8 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11183_0_0v (by simp) n11183_0_0t8
private theorem n11183_0_0j9 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11183_0_0v (by simp) n11183_0_0t9
private theorem n11183_0_0j4 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11183_valid endpointValue11184_valid endpointPass11183_4
private theorem n11183_0_0j10 : SpanFeatureComponent (atomOwner ⟨11183,by decide⟩) 138 (⟨120079,172800,by decide,by decide⟩ : ℚ) (⟨61482439,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11183_valid endpointValue11184_valid endpointPass11183_10
theorem atomReplay11183 : Numerics.SpanFeatureBounds (atomOwner ⟨11183,by decide⟩) (atomSpan ⟨11183,by decide⟩) (atomLeft ⟨11183,by decide⟩) (atomRight ⟨11183,by decide⟩) := by
  have hs : atomSpan ⟨11183,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11183,by decide⟩ = (⟨120079,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11183,by decide⟩ = (⟨61482439,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11183_0_0j0
  · exact n11183_0_0j1
  · exact n11183_0_0j2
  · exact n11183_0_0j3
  · exact n11183_0_0j4
  · exact n11183_0_0j5
  · exact n11183_0_0j6
  · exact n11183_0_0j7
  · exact n11183_0_0j8
  · exact n11183_0_0j9
  · exact n11183_0_0j10
private theorem n11184_0_0j0 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11184_0_0v (by simp) n11184_0_0t0
private theorem n11184_0_0j1 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11184_0_0v (by simp) n11184_0_0t1
private theorem n11184_0_0j2 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11184_0_0v (by simp) n11184_0_0t2
private theorem n11184_0_0j3 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11184_0_0v (by simp) n11184_0_0t3
private theorem n11184_0_0j5 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11184_0_0v (by simp) n11184_0_0t5
private theorem n11184_0_0j6 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11184_0_0v (fun _ => activeSpan138) n11184_0_0t6
private theorem n11184_0_0j7 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11184_0_0v (by simp) n11184_0_0t7
private theorem n11184_0_0j8 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11184_0_0v (by simp) n11184_0_0t8
private theorem n11184_0_0j9 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11184_0_0v (by simp) n11184_0_0t9
private theorem n11184_0_0j4 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11184_valid endpointValue11185_valid endpointPass11184_4
private theorem n11184_0_0j10 : SpanFeatureComponent (atomOwner ⟨11184,by decide⟩) 138 (⟨61482439,88473600,by decide,by decide⟩ : ℚ) (⟨284649,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11184_valid endpointValue11185_valid endpointPass11184_10
theorem atomReplay11184 : Numerics.SpanFeatureBounds (atomOwner ⟨11184,by decide⟩) (atomSpan ⟨11184,by decide⟩) (atomLeft ⟨11184,by decide⟩) (atomRight ⟨11184,by decide⟩) := by
  have hs : atomSpan ⟨11184,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11184,by decide⟩ = (⟨61482439,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11184,by decide⟩ = (⟨284649,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11184_0_0j0
  · exact n11184_0_0j1
  · exact n11184_0_0j2
  · exact n11184_0_0j3
  · exact n11184_0_0j4
  · exact n11184_0_0j5
  · exact n11184_0_0j6
  · exact n11184_0_0j7
  · exact n11184_0_0j8
  · exact n11184_0_0j9
  · exact n11184_0_0j10
private theorem n11185_0_0j0 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11185_0_0v (by simp) n11185_0_0t0
private theorem n11185_0_0j1 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11185_0_0v (by simp) n11185_0_0t1
private theorem n11185_0_0j2 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11185_0_0v (by simp) n11185_0_0t2
private theorem n11185_0_0j3 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11185_0_0v (by simp) n11185_0_0t3
private theorem n11185_0_0j5 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11185_0_0v (by simp) n11185_0_0t5
private theorem n11185_0_0j6 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11185_0_0v (fun _ => activeSpan138) n11185_0_0t6
private theorem n11185_0_0j7 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11185_0_0v (by simp) n11185_0_0t7
private theorem n11185_0_0j8 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11185_0_0v (by simp) n11185_0_0t8
private theorem n11185_0_0j9 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11185_0_0v (by simp) n11185_0_0t9
private theorem n11185_0_0j4 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11185_valid endpointValue11186_valid endpointPass11185_4
private theorem n11185_0_0j10 : SpanFeatureComponent (atomOwner ⟨11185,by decide⟩) 138 (⟨284649,409600,by decide,by decide⟩ : ℚ) (⟨61485677,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11185_valid endpointValue11186_valid endpointPass11185_10
theorem atomReplay11185 : Numerics.SpanFeatureBounds (atomOwner ⟨11185,by decide⟩) (atomSpan ⟨11185,by decide⟩) (atomLeft ⟨11185,by decide⟩) (atomRight ⟨11185,by decide⟩) := by
  have hs : atomSpan ⟨11185,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11185,by decide⟩ = (⟨284649,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11185,by decide⟩ = (⟨61485677,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11185_0_0j0
  · exact n11185_0_0j1
  · exact n11185_0_0j2
  · exact n11185_0_0j3
  · exact n11185_0_0j4
  · exact n11185_0_0j5
  · exact n11185_0_0j6
  · exact n11185_0_0j7
  · exact n11185_0_0j8
  · exact n11185_0_0j9
  · exact n11185_0_0j10
private theorem n11186_0_0j0 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11186_0_0v (by simp) n11186_0_0t0
private theorem n11186_0_0j1 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11186_0_0v (by simp) n11186_0_0t1
private theorem n11186_0_0j2 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11186_0_0v (by simp) n11186_0_0t2
private theorem n11186_0_0j3 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11186_0_0v (by simp) n11186_0_0t3
private theorem n11186_0_0j5 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11186_0_0v (by simp) n11186_0_0t5
private theorem n11186_0_0j6 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11186_0_0v (fun _ => activeSpan138) n11186_0_0t6
private theorem n11186_0_0j7 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11186_0_0v (by simp) n11186_0_0t7
private theorem n11186_0_0j8 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11186_0_0v (by simp) n11186_0_0t8
private theorem n11186_0_0j9 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11186_0_0v (by simp) n11186_0_0t9
private theorem n11186_0_0j4 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11186_valid endpointValue11187_valid endpointPass11186_4
private theorem n11186_0_0j10 : SpanFeatureComponent (atomOwner ⟨11186,by decide⟩) 138 (⟨61485677,88473600,by decide,by decide⟩ : ℚ) (⟨960733,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11186_valid endpointValue11187_valid endpointPass11186_10
theorem atomReplay11186 : Numerics.SpanFeatureBounds (atomOwner ⟨11186,by decide⟩) (atomSpan ⟨11186,by decide⟩) (atomLeft ⟨11186,by decide⟩) (atomRight ⟨11186,by decide⟩) := by
  have hs : atomSpan ⟨11186,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11186,by decide⟩ = (⟨61485677,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11186,by decide⟩ = (⟨960733,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11186_0_0j0
  · exact n11186_0_0j1
  · exact n11186_0_0j2
  · exact n11186_0_0j3
  · exact n11186_0_0j4
  · exact n11186_0_0j5
  · exact n11186_0_0j6
  · exact n11186_0_0j7
  · exact n11186_0_0j8
  · exact n11186_0_0j9
  · exact n11186_0_0j10
private theorem n11187_0_0j0 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11187_0_0v (by simp) n11187_0_0t0
private theorem n11187_0_0j1 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11187_0_0v (by simp) n11187_0_0t1
private theorem n11187_0_0j2 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11187_0_0v (by simp) n11187_0_0t2
private theorem n11187_0_0j3 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11187_0_0v (by simp) n11187_0_0t3
private theorem n11187_0_0j5 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11187_0_0v (by simp) n11187_0_0t5
private theorem n11187_0_0j6 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11187_0_0v (fun _ => activeSpan138) n11187_0_0t6
private theorem n11187_0_0j7 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11187_0_0v (by simp) n11187_0_0t7
private theorem n11187_0_0j8 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11187_0_0v (by simp) n11187_0_0t8
private theorem n11187_0_0j9 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11187_0_0v (by simp) n11187_0_0t9
private theorem n11187_0_0j4 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11187_valid endpointValue11188_valid endpointPass11187_4
private theorem n11187_0_0j10 : SpanFeatureComponent (atomOwner ⟨11187,by decide⟩) 138 (⟨960733,1382400,by decide,by decide⟩ : ℚ) (⟨7686073,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11187_valid endpointValue11188_valid endpointPass11187_10
theorem atomReplay11187 : Numerics.SpanFeatureBounds (atomOwner ⟨11187,by decide⟩) (atomSpan ⟨11187,by decide⟩) (atomLeft ⟨11187,by decide⟩) (atomRight ⟨11187,by decide⟩) := by
  have hs : atomSpan ⟨11187,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11187,by decide⟩ = (⟨960733,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11187,by decide⟩ = (⟨7686073,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11187_0_0j0
  · exact n11187_0_0j1
  · exact n11187_0_0j2
  · exact n11187_0_0j3
  · exact n11187_0_0j4
  · exact n11187_0_0j5
  · exact n11187_0_0j6
  · exact n11187_0_0j7
  · exact n11187_0_0j8
  · exact n11187_0_0j9
  · exact n11187_0_0j10
private theorem n11188_0_0j0 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11188_0_0v (by simp) n11188_0_0t0
private theorem n11188_0_0j1 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11188_0_0v (by simp) n11188_0_0t1
private theorem n11188_0_0j2 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11188_0_0v (by simp) n11188_0_0t2
private theorem n11188_0_0j3 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11188_0_0v (by simp) n11188_0_0t3
private theorem n11188_0_0j5 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11188_0_0v (by simp) n11188_0_0t5
private theorem n11188_0_0j6 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11188_0_0v (fun _ => activeSpan138) n11188_0_0t6
private theorem n11188_0_0j7 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11188_0_0v (by simp) n11188_0_0t7
private theorem n11188_0_0j8 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11188_0_0v (by simp) n11188_0_0t8
private theorem n11188_0_0j9 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11188_0_0v (by simp) n11188_0_0t9
private theorem n11188_0_0j4 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion153.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11188_valid endpointValue11189_valid endpointPass11188_4
private theorem n11188_0_0j10 : SpanFeatureComponent (atomOwner ⟨11188,by decide⟩) 138 (⟨7686073,11059200,by decide,by decide⟩ : ℚ) (⟨139,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion401.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11188_valid endpointValue11189_valid endpointPass11188_10
theorem atomReplay11188 : Numerics.SpanFeatureBounds (atomOwner ⟨11188,by decide⟩) (atomSpan ⟨11188,by decide⟩) (atomLeft ⟨11188,by decide⟩) (atomRight ⟨11188,by decide⟩) := by
  have hs : atomSpan ⟨11188,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11188,by decide⟩ = (⟨7686073,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11188,by decide⟩ = (⟨139,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11188_0_0j0
  · exact n11188_0_0j1
  · exact n11188_0_0j2
  · exact n11188_0_0j3
  · exact n11188_0_0j4
  · exact n11188_0_0j5
  · exact n11188_0_0j6
  · exact n11188_0_0j7
  · exact n11188_0_0j8
  · exact n11188_0_0j9
  · exact n11188_0_0j10
private theorem n11189_0_0j0 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11189_0_0v (by simp) n11189_0_0t0
private theorem n11189_0_0j1 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11189_0_0v (by simp) n11189_0_0t1
private theorem n11189_0_0j2 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11189_0_0v (by simp) n11189_0_0t2
private theorem n11189_0_0j3 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11189_0_0v (by simp) n11189_0_0t3
private theorem n11189_0_0j5 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11189_0_0v (by simp) n11189_0_0t5
private theorem n11189_0_0j6 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11189_0_0v (fun _ => activeSpan139) n11189_0_0t6
private theorem n11189_0_0j7 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11189_0_0v (by simp) n11189_0_0t7
private theorem n11189_0_0j8 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11189_0_0v (by simp) n11189_0_0t8
private theorem n11189_0_0j9 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11189_0_0v (by simp) n11189_0_0t9
private theorem n11189_0_0j4 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11189_valid endpointValue11190_valid endpointPass11189_4
private theorem n11189_0_0j10 : SpanFeatureComponent (atomOwner ⟨11189,by decide⟩) 139 (⟨139,200,by decide,by decide⟩ : ℚ) (⟨1537243,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11189_valid endpointValue11190_valid endpointPass11189_10
theorem atomReplay11189 : Numerics.SpanFeatureBounds (atomOwner ⟨11189,by decide⟩) (atomSpan ⟨11189,by decide⟩) (atomLeft ⟨11189,by decide⟩) (atomRight ⟨11189,by decide⟩) := by
  have hs : atomSpan ⟨11189,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11189,by decide⟩ = (⟨139,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11189,by decide⟩ = (⟨1537243,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11189_0_0j0
  · exact n11189_0_0j1
  · exact n11189_0_0j2
  · exact n11189_0_0j3
  · exact n11189_0_0j4
  · exact n11189_0_0j5
  · exact n11189_0_0j6
  · exact n11189_0_0j7
  · exact n11189_0_0j8
  · exact n11189_0_0j9
  · exact n11189_0_0j10
private theorem n11190_0_0j0 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11190_0_0v (by simp) n11190_0_0t0
private theorem n11190_0_0j1 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11190_0_0v (by simp) n11190_0_0t1
private theorem n11190_0_0j2 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11190_0_0v (by simp) n11190_0_0t2
private theorem n11190_0_0j3 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11190_0_0v (by simp) n11190_0_0t3
private theorem n11190_0_0j5 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11190_0_0v (by simp) n11190_0_0t5
private theorem n11190_0_0j6 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11190_0_0v (fun _ => activeSpan139) n11190_0_0t6
private theorem n11190_0_0j7 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11190_0_0v (by simp) n11190_0_0t7
private theorem n11190_0_0j8 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11190_0_0v (by simp) n11190_0_0t8
private theorem n11190_0_0j9 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11190_0_0v (by simp) n11190_0_0t9
private theorem n11190_0_0j4 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11190_valid endpointValue11191_valid endpointPass11190_4
private theorem n11190_0_0j10 : SpanFeatureComponent (atomOwner ⟨11190,by decide⟩) 139 (⟨1537243,2211840,by decide,by decide⟩ : ℚ) (⟨2277423,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11190_valid endpointValue11191_valid endpointPass11190_10
theorem atomReplay11190 : Numerics.SpanFeatureBounds (atomOwner ⟨11190,by decide⟩) (atomSpan ⟨11190,by decide⟩) (atomLeft ⟨11190,by decide⟩) (atomRight ⟨11190,by decide⟩) := by
  have hs : atomSpan ⟨11190,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11190,by decide⟩ = (⟨1537243,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11190,by decide⟩ = (⟨2277423,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11190_0_0j0
  · exact n11190_0_0j1
  · exact n11190_0_0j2
  · exact n11190_0_0j3
  · exact n11190_0_0j4
  · exact n11190_0_0j5
  · exact n11190_0_0j6
  · exact n11190_0_0j7
  · exact n11190_0_0j8
  · exact n11190_0_0j9
  · exact n11190_0_0j10
private theorem n11191_0_0j0 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11191_0_0v (by simp) n11191_0_0t0
private theorem n11191_0_0j1 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11191_0_0v (by simp) n11191_0_0t1
private theorem n11191_0_0j2 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11191_0_0v (by simp) n11191_0_0t2
private theorem n11191_0_0j3 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11191_0_0v (by simp) n11191_0_0t3
private theorem n11191_0_0j5 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11191_0_0v (by simp) n11191_0_0t5
private theorem n11191_0_0j6 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11191_0_0v (fun _ => activeSpan139) n11191_0_0t6
private theorem n11191_0_0j7 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11191_0_0v (by simp) n11191_0_0t7
private theorem n11191_0_0j8 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11191_0_0v (by simp) n11191_0_0t8
private theorem n11191_0_0j9 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11191_0_0v (by simp) n11191_0_0t9
private theorem n11191_0_0j4 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11191_valid endpointValue11192_valid endpointPass11191_4
private theorem n11191_0_0j10 : SpanFeatureComponent (atomOwner ⟨11191,by decide⟩) 139 (⟨2277423,3276800,by decide,by decide⟩ : ℚ) (⟨960803,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11191_valid endpointValue11192_valid endpointPass11191_10
theorem atomReplay11191 : Numerics.SpanFeatureBounds (atomOwner ⟨11191,by decide⟩) (atomSpan ⟨11191,by decide⟩) (atomLeft ⟨11191,by decide⟩) (atomRight ⟨11191,by decide⟩) := by
  have hs : atomSpan ⟨11191,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11191,by decide⟩ = (⟨2277423,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11191,by decide⟩ = (⟨960803,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11191_0_0j0
  · exact n11191_0_0j1
  · exact n11191_0_0j2
  · exact n11191_0_0j3
  · exact n11191_0_0j4
  · exact n11191_0_0j5
  · exact n11191_0_0j6
  · exact n11191_0_0j7
  · exact n11191_0_0j8
  · exact n11191_0_0j9
  · exact n11191_0_0j10
private theorem n11192_0_0j0 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11192_0_0v (by simp) n11192_0_0t0
private theorem n11192_0_0j1 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11192_0_0v (by simp) n11192_0_0t1
private theorem n11192_0_0j2 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11192_0_0v (by simp) n11192_0_0t2
private theorem n11192_0_0j3 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11192_0_0v (by simp) n11192_0_0t3
private theorem n11192_0_0j5 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11192_0_0v (by simp) n11192_0_0t5
private theorem n11192_0_0j6 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11192_0_0v (fun _ => activeSpan139) n11192_0_0t6
private theorem n11192_0_0j7 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11192_0_0v (by simp) n11192_0_0t7
private theorem n11192_0_0j8 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11192_0_0v (by simp) n11192_0_0t8
private theorem n11192_0_0j9 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11192_0_0v (by simp) n11192_0_0t9
private theorem n11192_0_0j4 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11192_valid endpointValue11193_valid endpointPass11192_4
private theorem n11192_0_0j10 : SpanFeatureComponent (atomOwner ⟨11192,by decide⟩) 139 (⟨960803,1382400,by decide,by decide⟩ : ℚ) (⟨3643969,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11192_valid endpointValue11193_valid endpointPass11192_10
theorem atomReplay11192 : Numerics.SpanFeatureBounds (atomOwner ⟨11192,by decide⟩) (atomSpan ⟨11192,by decide⟩) (atomLeft ⟨11192,by decide⟩) (atomRight ⟨11192,by decide⟩) := by
  have hs : atomSpan ⟨11192,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11192,by decide⟩ = (⟨960803,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11192,by decide⟩ = (⟨3643969,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11192_0_0j0
  · exact n11192_0_0j1
  · exact n11192_0_0j2
  · exact n11192_0_0j3
  · exact n11192_0_0j4
  · exact n11192_0_0j5
  · exact n11192_0_0j6
  · exact n11192_0_0j7
  · exact n11192_0_0j8
  · exact n11192_0_0j9
  · exact n11192_0_0j10
private theorem n11193_0_0j0 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11193_0_0v (by simp) n11193_0_0t0
private theorem n11193_0_0j1 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11193_0_0v (by simp) n11193_0_0t1
private theorem n11193_0_0j2 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11193_0_0v (by simp) n11193_0_0t2
private theorem n11193_0_0j3 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11193_0_0v (by simp) n11193_0_0t3
private theorem n11193_0_0j5 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11193_0_0v (by simp) n11193_0_0t5
private theorem n11193_0_0j6 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11193_0_0v (fun _ => activeSpan139) n11193_0_0t6
private theorem n11193_0_0j7 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11193_0_0v (by simp) n11193_0_0t7
private theorem n11193_0_0j8 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11193_0_0v (by simp) n11193_0_0t8
private theorem n11193_0_0j9 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11193_0_0v (by simp) n11193_0_0t9
private theorem n11193_0_0j4 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11193_valid endpointValue11194_valid endpointPass11193_4
private theorem n11193_0_0j10 : SpanFeatureComponent (atomOwner ⟨11193,by decide⟩) 139 (⟨3643969,5242880,by decide,by decide⟩ : ℚ) (⟨61492627,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11193_valid endpointValue11194_valid endpointPass11193_10
theorem atomReplay11193 : Numerics.SpanFeatureBounds (atomOwner ⟨11193,by decide⟩) (atomSpan ⟨11193,by decide⟩) (atomLeft ⟨11193,by decide⟩) (atomRight ⟨11193,by decide⟩) := by
  have hs : atomSpan ⟨11193,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11193,by decide⟩ = (⟨3643969,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11193,by decide⟩ = (⟨61492627,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11193_0_0j0
  · exact n11193_0_0j1
  · exact n11193_0_0j2
  · exact n11193_0_0j3
  · exact n11193_0_0j4
  · exact n11193_0_0j5
  · exact n11193_0_0j6
  · exact n11193_0_0j7
  · exact n11193_0_0j8
  · exact n11193_0_0j9
  · exact n11193_0_0j10
private theorem n11194_0_0j0 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11194_0_0v (by simp) n11194_0_0t0
private theorem n11194_0_0j1 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11194_0_0v (by simp) n11194_0_0t1
private theorem n11194_0_0j2 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11194_0_0v (by simp) n11194_0_0t2
private theorem n11194_0_0j3 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11194_0_0v (by simp) n11194_0_0t3
private theorem n11194_0_0j5 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11194_0_0v (by simp) n11194_0_0t5
private theorem n11194_0_0j6 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11194_0_0v (fun _ => activeSpan139) n11194_0_0t6
private theorem n11194_0_0j7 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11194_0_0v (by simp) n11194_0_0t7
private theorem n11194_0_0j8 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11194_0_0v (by simp) n11194_0_0t8
private theorem n11194_0_0j9 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11194_0_0v (by simp) n11194_0_0t9
private theorem n11194_0_0j4 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11194_valid endpointValue11195_valid endpointPass11194_4
private theorem n11194_0_0j10 : SpanFeatureComponent (atomOwner ⟨11194,by decide⟩) 139 (⟨61492627,88473600,by decide,by decide⟩ : ℚ) (⟨491946733,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11194_valid endpointValue11195_valid endpointPass11194_10
theorem atomReplay11194 : Numerics.SpanFeatureBounds (atomOwner ⟨11194,by decide⟩) (atomSpan ⟨11194,by decide⟩) (atomLeft ⟨11194,by decide⟩) (atomRight ⟨11194,by decide⟩) := by
  have hs : atomSpan ⟨11194,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11194,by decide⟩ = (⟨61492627,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11194,by decide⟩ = (⟨491946733,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11194_0_0j0
  · exact n11194_0_0j1
  · exact n11194_0_0j2
  · exact n11194_0_0j3
  · exact n11194_0_0j4
  · exact n11194_0_0j5
  · exact n11194_0_0j6
  · exact n11194_0_0j7
  · exact n11194_0_0j8
  · exact n11194_0_0j9
  · exact n11194_0_0j10
private theorem n11195_0_0j0 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11195_0_0v (by simp) n11195_0_0t0
private theorem n11195_0_0j1 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11195_0_0v (by simp) n11195_0_0t1
private theorem n11195_0_0j2 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11195_0_0v (by simp) n11195_0_0t2
private theorem n11195_0_0j3 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11195_0_0v (by simp) n11195_0_0t3
private theorem n11195_0_0j5 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11195_0_0v (by simp) n11195_0_0t5
private theorem n11195_0_0j6 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11195_0_0v (fun _ => activeSpan139) n11195_0_0t6
private theorem n11195_0_0j7 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11195_0_0v (by simp) n11195_0_0t7
private theorem n11195_0_0j8 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11195_0_0v (by simp) n11195_0_0t8
private theorem n11195_0_0j9 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11195_0_0v (by simp) n11195_0_0t9
private theorem n11195_0_0j4 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11195_valid endpointValue11196_valid endpointPass11195_4
private theorem n11195_0_0j10 : SpanFeatureComponent (atomOwner ⟨11195,by decide⟩) 139 (⟨491946733,707788800,by decide,by decide⟩ : ℚ) (⟨56939,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11195_valid endpointValue11196_valid endpointPass11195_10
theorem atomReplay11195 : Numerics.SpanFeatureBounds (atomOwner ⟨11195,by decide⟩) (atomSpan ⟨11195,by decide⟩) (atomLeft ⟨11195,by decide⟩) (atomRight ⟨11195,by decide⟩) := by
  have hs : atomSpan ⟨11195,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11195,by decide⟩ = (⟨491946733,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11195,by decide⟩ = (⟨56939,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11195_0_0j0
  · exact n11195_0_0j1
  · exact n11195_0_0j2
  · exact n11195_0_0j3
  · exact n11195_0_0j4
  · exact n11195_0_0j5
  · exact n11195_0_0j6
  · exact n11195_0_0j7
  · exact n11195_0_0j8
  · exact n11195_0_0j9
  · exact n11195_0_0j10
private theorem n11196_0_0j0 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11196_0_0v (by simp) n11196_0_0t0
private theorem n11196_0_0j1 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11196_0_0v (by simp) n11196_0_0t1
private theorem n11196_0_0j2 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11196_0_0v (by simp) n11196_0_0t2
private theorem n11196_0_0j3 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11196_0_0v (by simp) n11196_0_0t3
private theorem n11196_0_0j5 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11196_0_0v (by simp) n11196_0_0t5
private theorem n11196_0_0j6 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11196_0_0v (fun _ => activeSpan139) n11196_0_0t6
private theorem n11196_0_0j7 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11196_0_0v (by simp) n11196_0_0t7
private theorem n11196_0_0j8 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11196_0_0v (by simp) n11196_0_0t8
private theorem n11196_0_0j9 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11196_0_0v (by simp) n11196_0_0t9
private theorem n11196_0_0j4 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11196_valid endpointValue11197_valid endpointPass11196_4
private theorem n11196_0_0j10 : SpanFeatureComponent (atomOwner ⟨11196,by decide⟩) 139 (⟨56939,81920,by decide,by decide⟩ : ℚ) (⟨491959691,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11196_valid endpointValue11197_valid endpointPass11196_10
theorem atomReplay11196 : Numerics.SpanFeatureBounds (atomOwner ⟨11196,by decide⟩) (atomSpan ⟨11196,by decide⟩) (atomLeft ⟨11196,by decide⟩) (atomRight ⟨11196,by decide⟩) := by
  have hs : atomSpan ⟨11196,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11196,by decide⟩ = (⟨56939,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11196,by decide⟩ = (⟨491959691,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11196_0_0j0
  · exact n11196_0_0j1
  · exact n11196_0_0j2
  · exact n11196_0_0j3
  · exact n11196_0_0j4
  · exact n11196_0_0j5
  · exact n11196_0_0j6
  · exact n11196_0_0j7
  · exact n11196_0_0j8
  · exact n11196_0_0j9
  · exact n11196_0_0j10
private theorem n11197_0_0j0 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11197_0_0v (by simp) n11197_0_0t0
private theorem n11197_0_0j1 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11197_0_0v (by simp) n11197_0_0t1
private theorem n11197_0_0j2 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11197_0_0v (by simp) n11197_0_0t2
private theorem n11197_0_0j3 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11197_0_0v (by simp) n11197_0_0t3
private theorem n11197_0_0j5 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11197_0_0v (by simp) n11197_0_0t5
private theorem n11197_0_0j6 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11197_0_0v (fun _ => activeSpan139) n11197_0_0t6
private theorem n11197_0_0j7 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11197_0_0v (by simp) n11197_0_0t7
private theorem n11197_0_0j8 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11197_0_0v (by simp) n11197_0_0t8
private theorem n11197_0_0j9 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11197_0_0v (by simp) n11197_0_0t9
private theorem n11197_0_0j4 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11197_valid endpointValue11198_valid endpointPass11197_4
private theorem n11197_0_0j10 : SpanFeatureComponent (atomOwner ⟨11197,by decide⟩) 139 (⟨491959691,707788800,by decide,by decide⟩ : ℚ) (⟨12299173,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11197_valid endpointValue11198_valid endpointPass11197_10
theorem atomReplay11197 : Numerics.SpanFeatureBounds (atomOwner ⟨11197,by decide⟩) (atomSpan ⟨11197,by decide⟩) (atomLeft ⟨11197,by decide⟩) (atomRight ⟨11197,by decide⟩) := by
  have hs : atomSpan ⟨11197,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11197,by decide⟩ = (⟨491959691,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11197,by decide⟩ = (⟨12299173,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11197_0_0j0
  · exact n11197_0_0j1
  · exact n11197_0_0j2
  · exact n11197_0_0j3
  · exact n11197_0_0j4
  · exact n11197_0_0j5
  · exact n11197_0_0j6
  · exact n11197_0_0j7
  · exact n11197_0_0j8
  · exact n11197_0_0j9
  · exact n11197_0_0j10
private theorem n11198_0_0j0 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11198_0_0v (by simp) n11198_0_0t0
private theorem n11198_0_0j1 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11198_0_0v (by simp) n11198_0_0t1
private theorem n11198_0_0j2 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11198_0_0v (by simp) n11198_0_0t2
private theorem n11198_0_0j3 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11198_0_0v (by simp) n11198_0_0t3
private theorem n11198_0_0j5 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11198_0_0v (by simp) n11198_0_0t5
private theorem n11198_0_0j6 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11198_0_0v (fun _ => activeSpan139) n11198_0_0t6
private theorem n11198_0_0j7 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11198_0_0v (by simp) n11198_0_0t7
private theorem n11198_0_0j8 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11198_0_0v (by simp) n11198_0_0t8
private theorem n11198_0_0j9 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11198_0_0v (by simp) n11198_0_0t9
private theorem n11198_0_0j4 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11198_valid endpointValue11199_valid endpointPass11198_4
private theorem n11198_0_0j10 : SpanFeatureComponent (atomOwner ⟨11198,by decide⟩) 139 (⟨12299173,17694720,by decide,by decide⟩ : ℚ) (⟨18221283,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11198_valid endpointValue11199_valid endpointPass11198_10
theorem atomReplay11198 : Numerics.SpanFeatureBounds (atomOwner ⟨11198,by decide⟩) (atomSpan ⟨11198,by decide⟩) (atomLeft ⟨11198,by decide⟩) (atomRight ⟨11198,by decide⟩) := by
  have hs : atomSpan ⟨11198,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11198,by decide⟩ = (⟨12299173,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11198,by decide⟩ = (⟨18221283,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11198_0_0j0
  · exact n11198_0_0j1
  · exact n11198_0_0j2
  · exact n11198_0_0j3
  · exact n11198_0_0j4
  · exact n11198_0_0j5
  · exact n11198_0_0j6
  · exact n11198_0_0j7
  · exact n11198_0_0j8
  · exact n11198_0_0j9
  · exact n11198_0_0j10
private theorem n11199_0_0j0 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11199_0_0v (by simp) n11199_0_0t0
private theorem n11199_0_0j1 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11199_0_0v (by simp) n11199_0_0t1
private theorem n11199_0_0j2 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11199_0_0v (by simp) n11199_0_0t2
private theorem n11199_0_0j3 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11199_0_0v (by simp) n11199_0_0t3
private theorem n11199_0_0j5 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11199_0_0v (by simp) n11199_0_0t5
private theorem n11199_0_0j6 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11199_0_0v (fun _ => activeSpan139) n11199_0_0t6
private theorem n11199_0_0j7 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11199_0_0v (by simp) n11199_0_0t7
private theorem n11199_0_0j8 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11199_0_0v (by simp) n11199_0_0t8
private theorem n11199_0_0j9 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11199_0_0v (by simp) n11199_0_0t9
private theorem n11199_0_0j4 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11199_valid endpointValue11200_valid endpointPass11199_4
private theorem n11199_0_0j10 : SpanFeatureComponent (atomOwner ⟨11199,by decide⟩) 139 (⟨18221283,26214400,by decide,by decide⟩ : ℚ) (⟨120113,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11199_valid endpointValue11200_valid endpointPass11199_10
theorem atomReplay11199 : Numerics.SpanFeatureBounds (atomOwner ⟨11199,by decide⟩) (atomSpan ⟨11199,by decide⟩) (atomLeft ⟨11199,by decide⟩) (atomRight ⟨11199,by decide⟩) := by
  have hs : atomSpan ⟨11199,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11199,by decide⟩ = (⟨18221283,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11199,by decide⟩ = (⟨120113,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11199_0_0j0
  · exact n11199_0_0j1
  · exact n11199_0_0j2
  · exact n11199_0_0j3
  · exact n11199_0_0j4
  · exact n11199_0_0j5
  · exact n11199_0_0j6
  · exact n11199_0_0j7
  · exact n11199_0_0j8
  · exact n11199_0_0j9
  · exact n11199_0_0j10

theorem replayPart349 : CoversIndices AtomReplayed 11168 11200 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11168 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11168
  · intro h
    exact atomReplay11169
  · intro h
    exact atomReplay11170
  · intro h
    exact atomReplay11171
  · intro h
    exact atomReplay11172
  · intro h
    exact atomReplay11173
  · intro h
    exact atomReplay11174
  · intro h
    exact atomReplay11175
  · intro h
    exact atomReplay11176
  · intro h
    exact atomReplay11177
  · intro h
    exact atomReplay11178
  · intro h
    exact atomReplay11179
  · intro h
    exact atomReplay11180
  · intro h
    exact atomReplay11181
  · intro h
    exact atomReplay11182
  · intro h
    exact atomReplay11183
  · intro h
    exact atomReplay11184
  · intro h
    exact atomReplay11185
  · intro h
    exact atomReplay11186
  · intro h
    exact atomReplay11187
  · intro h
    exact atomReplay11188
  · intro h
    exact atomReplay11189
  · intro h
    exact atomReplay11190
  · intro h
    exact atomReplay11191
  · intro h
    exact atomReplay11192
  · intro h
    exact atomReplay11193
  · intro h
    exact atomReplay11194
  · intro h
    exact atomReplay11195
  · intro h
    exact atomReplay11196
  · intro h
    exact atomReplay11197
  · intro h
    exact atomReplay11198
  · intro h
    exact atomReplay11199
end Frankl.CertificateFeature
