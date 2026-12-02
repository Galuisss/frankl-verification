import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part248
import Frankl.CertificateFeatureReplay.Part246
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7936_0_0j0 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7936_0_0v (by simp) n7936_0_0t0
private theorem n7936_0_0j1 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7936_0_0v (by simp) n7936_0_0t1
private theorem n7936_0_0j2 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7936_0_0v (by simp) n7936_0_0t2
private theorem n7936_0_0j3 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7936_0_0v (by simp) n7936_0_0t3
private theorem n7936_0_0j5 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7936_0_0v (by simp) n7936_0_0t5
private theorem n7936_0_0j6 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7936_0_0v (fun _ => activeSpan132) n7936_0_0t6
private theorem n7936_0_0j7 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7936_0_0v (by simp) n7936_0_0t7
private theorem n7936_0_0j8 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7936_0_0v (by simp) n7936_0_0t8
private theorem n7936_0_0j9 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7936_0_0v (by simp) n7936_0_0t9
private theorem n7936_0_0j4 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7936_valid endpointValue7937_valid endpointPass7936_4
private theorem n7936_0_0j10 : SpanFeatureComponent (atomOwner ⟨7936,by decide⟩) 132 (⟨3589,5400,by decide,by decide⟩ : ℚ) (⟨139385197,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7936_valid endpointValue7937_valid endpointPass7936_10
theorem atomReplay7936 : Numerics.SpanFeatureBounds (atomOwner ⟨7936,by decide⟩) (atomSpan ⟨7936,by decide⟩) (atomLeft ⟨7936,by decide⟩) (atomRight ⟨7936,by decide⟩) := by
  have hs : atomSpan ⟨7936,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7936,by decide⟩ = (⟨3589,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7936,by decide⟩ = (⟨139385197,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7936_0_0j0
  · exact n7936_0_0j1
  · exact n7936_0_0j2
  · exact n7936_0_0j3
  · exact n7936_0_0j4
  · exact n7936_0_0j5
  · exact n7936_0_0j6
  · exact n7936_0_0j7
  · exact n7936_0_0j8
  · exact n7936_0_0j9
  · exact n7936_0_0j10
private theorem n7937_0_0j0 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7937_0_0v (by simp) n7937_0_0t0
private theorem n7937_0_0j1 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7937_0_0v (by simp) n7937_0_0t1
private theorem n7937_0_0j2 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7937_0_0v (by simp) n7937_0_0t2
private theorem n7937_0_0j3 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7937_0_0v (by simp) n7937_0_0t3
private theorem n7937_0_0j5 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7937_0_0v (by simp) n7937_0_0t5
private theorem n7937_0_0j6 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7937_0_0v (fun _ => activeSpan132) n7937_0_0t6
private theorem n7937_0_0j7 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7937_0_0v (by simp) n7937_0_0t7
private theorem n7937_0_0j8 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7937_0_0v (by simp) n7937_0_0t8
private theorem n7937_0_0j9 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7937_0_0v (by simp) n7937_0_0t9
private theorem n7937_0_0j4 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7937_valid endpointValue7938_valid endpointPass7937_4
private theorem n7937_0_0j10 : SpanFeatureComponent (atomOwner ⟨7937,by decide⟩) 132 (⟨139385197,209715200,by decide,by decide⟩ : ℚ) (⟨18817303,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7937_valid endpointValue7938_valid endpointPass7937_10
theorem atomReplay7937 : Numerics.SpanFeatureBounds (atomOwner ⟨7937,by decide⟩) (atomSpan ⟨7937,by decide⟩) (atomLeft ⟨7937,by decide⟩) (atomRight ⟨7937,by decide⟩) := by
  have hs : atomSpan ⟨7937,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7937,by decide⟩ = (⟨139385197,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7937,by decide⟩ = (⟨18817303,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7937_0_0j0
  · exact n7937_0_0j1
  · exact n7937_0_0j2
  · exact n7937_0_0j3
  · exact n7937_0_0j4
  · exact n7937_0_0j5
  · exact n7937_0_0j6
  · exact n7937_0_0j7
  · exact n7937_0_0j8
  · exact n7937_0_0j9
  · exact n7937_0_0j10
private theorem n7938_0_0j0 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7938_0_0v (by simp) n7938_0_0t0
private theorem n7938_0_0j1 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7938_0_0v (by simp) n7938_0_0t1
private theorem n7938_0_0j2 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7938_0_0v (by simp) n7938_0_0t2
private theorem n7938_0_0j3 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7938_0_0v (by simp) n7938_0_0t3
private theorem n7938_0_0j5 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7938_0_0v (by simp) n7938_0_0t5
private theorem n7938_0_0j6 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7938_0_0v (fun _ => activeSpan132) n7938_0_0t6
private theorem n7938_0_0j7 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7938_0_0v (by simp) n7938_0_0t7
private theorem n7938_0_0j8 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7938_0_0v (by simp) n7938_0_0t8
private theorem n7938_0_0j9 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7938_0_0v (by simp) n7938_0_0t9
private theorem n7938_0_0j4 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7938_valid endpointValue7939_valid endpointPass7938_4
private theorem n7938_0_0j10 : SpanFeatureComponent (atomOwner ⟨7938,by decide⟩) 132 (⟨18817303,28311552,by decide,by decide⟩ : ℚ) (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7938_valid endpointValue7939_valid endpointPass7938_10
theorem atomReplay7938 : Numerics.SpanFeatureBounds (atomOwner ⟨7938,by decide⟩) (atomSpan ⟨7938,by decide⟩) (atomLeft ⟨7938,by decide⟩) (atomRight ⟨7938,by decide⟩) := by
  have hs : atomSpan ⟨7938,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7938,by decide⟩ = (⟨18817303,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7938,by decide⟩ = (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7938_0_0j0
  · exact n7938_0_0j1
  · exact n7938_0_0j2
  · exact n7938_0_0j3
  · exact n7938_0_0j4
  · exact n7938_0_0j5
  · exact n7938_0_0j6
  · exact n7938_0_0j7
  · exact n7938_0_0j8
  · exact n7938_0_0j9
  · exact n7938_0_0j10
private theorem n7939_0_0j0 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7939_0_0v (by simp) n7939_0_0t0
private theorem n7939_0_0j1 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7939_0_0v (by simp) n7939_0_0t1
private theorem n7939_0_0j2 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7939_0_0v (by simp) n7939_0_0t2
private theorem n7939_0_0j3 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7939_0_0v (by simp) n7939_0_0t3
private theorem n7939_0_0j5 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7939_0_0v (by simp) n7939_0_0t5
private theorem n7939_0_0j6 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7939_0_0v (fun _ => activeSpan132) n7939_0_0t6
private theorem n7939_0_0j7 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7939_0_0v (by simp) n7939_0_0t7
private theorem n7939_0_0j8 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7939_0_0v (by simp) n7939_0_0t8
private theorem n7939_0_0j9 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7939_0_0v (by simp) n7939_0_0t9
private theorem n7939_0_0j4 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7939_valid endpointValue7940_valid endpointPass7939_4
private theorem n7939_0_0j10 : SpanFeatureComponent (atomOwner ⟨7939,by decide⟩) 132 (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) (⟨2177997,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7939_valid endpointValue7940_valid endpointPass7939_10
theorem atomReplay7939 : Numerics.SpanFeatureBounds (atomOwner ⟨7939,by decide⟩) (atomSpan ⟨7939,by decide⟩) (atomLeft ⟨7939,by decide⟩) (atomRight ⟨7939,by decide⟩) := by
  have hs : atomSpan ⟨7939,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7939,by decide⟩ = (⟨3763520101,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7939,by decide⟩ = (⟨2177997,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7939_0_0j0
  · exact n7939_0_0j1
  · exact n7939_0_0j2
  · exact n7939_0_0j3
  · exact n7939_0_0j4
  · exact n7939_0_0j5
  · exact n7939_0_0j6
  · exact n7939_0_0j7
  · exact n7939_0_0j8
  · exact n7939_0_0j9
  · exact n7939_0_0j10
private theorem n7940_0_0j0 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7940_0_0v (by simp) n7940_0_0t0
private theorem n7940_0_0j1 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7940_0_0v (by simp) n7940_0_0t1
private theorem n7940_0_0j2 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7940_0_0v (by simp) n7940_0_0t2
private theorem n7940_0_0j3 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7940_0_0v (by simp) n7940_0_0t3
private theorem n7940_0_0j5 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7940_0_0v (by simp) n7940_0_0t5
private theorem n7940_0_0j6 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7940_0_0v (fun _ => activeSpan132) n7940_0_0t6
private theorem n7940_0_0j7 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7940_0_0v (by simp) n7940_0_0t7
private theorem n7940_0_0j8 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7940_0_0v (by simp) n7940_0_0t8
private theorem n7940_0_0j9 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7940_0_0v (by simp) n7940_0_0t9
private theorem n7940_0_0j4 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7940_valid endpointValue7941_valid endpointPass7940_4
private theorem n7940_0_0j10 : SpanFeatureComponent (atomOwner ⟨7940,by decide⟩) 132 (⟨2177997,3276800,by decide,by decide⟩ : ℚ) (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7940_valid endpointValue7941_valid endpointPass7940_10
theorem atomReplay7940 : Numerics.SpanFeatureBounds (atomOwner ⟨7940,by decide⟩) (atomSpan ⟨7940,by decide⟩) (atomLeft ⟨7940,by decide⟩) (atomRight ⟨7940,by decide⟩) := by
  have hs : atomSpan ⟨7940,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7940,by decide⟩ = (⟨2177997,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7940,by decide⟩ = (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7940_0_0j0
  · exact n7940_0_0j1
  · exact n7940_0_0j2
  · exact n7940_0_0j3
  · exact n7940_0_0j4
  · exact n7940_0_0j5
  · exact n7940_0_0j6
  · exact n7940_0_0j7
  · exact n7940_0_0j8
  · exact n7940_0_0j9
  · exact n7940_0_0j10
private theorem n7941_0_0j0 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7941_0_0v (by simp) n7941_0_0t0
private theorem n7941_0_0j1 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7941_0_0v (by simp) n7941_0_0t1
private theorem n7941_0_0j2 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7941_0_0v (by simp) n7941_0_0t2
private theorem n7941_0_0j3 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7941_0_0v (by simp) n7941_0_0t3
private theorem n7941_0_0j5 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7941_0_0v (by simp) n7941_0_0t5
private theorem n7941_0_0j6 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7941_0_0v (fun _ => activeSpan132) n7941_0_0t6
private theorem n7941_0_0j7 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7941_0_0v (by simp) n7941_0_0t7
private theorem n7941_0_0j8 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7941_0_0v (by simp) n7941_0_0t8
private theorem n7941_0_0j9 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7941_0_0v (by simp) n7941_0_0t9
private theorem n7941_0_0j4 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7941_valid endpointValue7942_valid endpointPass7941_4
private theorem n7941_0_0j10 : SpanFeatureComponent (atomOwner ⟨7941,by decide⟩) 132 (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) (⟨470461733,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7941_valid endpointValue7942_valid endpointPass7941_10
theorem atomReplay7941 : Numerics.SpanFeatureBounds (atomOwner ⟨7941,by decide⟩) (atomSpan ⟨7941,by decide⟩) (atomLeft ⟨7941,by decide⟩) (atomRight ⟨7941,by decide⟩) := by
  have hs : atomSpan ⟨7941,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7941,by decide⟩ = (⟨3763636739,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7941,by decide⟩ = (⟨470461733,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7941_0_0j0
  · exact n7941_0_0j1
  · exact n7941_0_0j2
  · exact n7941_0_0j3
  · exact n7941_0_0j4
  · exact n7941_0_0j5
  · exact n7941_0_0j6
  · exact n7941_0_0j7
  · exact n7941_0_0j8
  · exact n7941_0_0j9
  · exact n7941_0_0j10
private theorem n7942_0_0j0 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7942_0_0v (by simp) n7942_0_0t0
private theorem n7942_0_0j1 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7942_0_0v (by simp) n7942_0_0t1
private theorem n7942_0_0j2 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7942_0_0v (by simp) n7942_0_0t2
private theorem n7942_0_0j3 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7942_0_0v (by simp) n7942_0_0t3
private theorem n7942_0_0j5 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7942_0_0v (by simp) n7942_0_0t5
private theorem n7942_0_0j6 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7942_0_0v (fun _ => activeSpan132) n7942_0_0t6
private theorem n7942_0_0j7 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7942_0_0v (by simp) n7942_0_0t7
private theorem n7942_0_0j8 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7942_0_0v (by simp) n7942_0_0t8
private theorem n7942_0_0j9 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7942_0_0v (by simp) n7942_0_0t9
private theorem n7942_0_0j4 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7942_valid endpointValue7943_valid endpointPass7942_4
private theorem n7942_0_0j10 : SpanFeatureComponent (atomOwner ⟨7942,by decide⟩) 132 (⟨470461733,707788800,by decide,by decide⟩ : ℚ) (⟨27879631,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7942_valid endpointValue7943_valid endpointPass7942_10
theorem atomReplay7942 : Numerics.SpanFeatureBounds (atomOwner ⟨7942,by decide⟩) (atomSpan ⟨7942,by decide⟩) (atomLeft ⟨7942,by decide⟩) (atomRight ⟨7942,by decide⟩) := by
  have hs : atomSpan ⟨7942,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7942,by decide⟩ = (⟨470461733,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7942,by decide⟩ = (⟨27879631,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7942_0_0j0
  · exact n7942_0_0j1
  · exact n7942_0_0j2
  · exact n7942_0_0j3
  · exact n7942_0_0j4
  · exact n7942_0_0j5
  · exact n7942_0_0j6
  · exact n7942_0_0j7
  · exact n7942_0_0j8
  · exact n7942_0_0j9
  · exact n7942_0_0j10
private theorem n7943_0_0j0 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7943_0_0v (by simp) n7943_0_0t0
private theorem n7943_0_0j1 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7943_0_0v (by simp) n7943_0_0t1
private theorem n7943_0_0j2 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7943_0_0v (by simp) n7943_0_0t2
private theorem n7943_0_0j3 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7943_0_0v (by simp) n7943_0_0t3
private theorem n7943_0_0j5 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7943_0_0v (by simp) n7943_0_0t5
private theorem n7943_0_0j6 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7943_0_0v (fun _ => activeSpan132) n7943_0_0t6
private theorem n7943_0_0j7 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7943_0_0v (by simp) n7943_0_0t7
private theorem n7943_0_0j8 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7943_0_0v (by simp) n7943_0_0t8
private theorem n7943_0_0j9 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7943_0_0v (by simp) n7943_0_0t9
private theorem n7943_0_0j4 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7943_valid endpointValue7944_valid endpointPass7943_4
private theorem n7943_0_0j10 : SpanFeatureComponent (atomOwner ⟨7943,by decide⟩) 132 (⟨27879631,41943040,by decide,by decide⟩ : ℚ) (⟨7351183,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7943_valid endpointValue7944_valid endpointPass7943_10
theorem atomReplay7943 : Numerics.SpanFeatureBounds (atomOwner ⟨7943,by decide⟩) (atomSpan ⟨7943,by decide⟩) (atomLeft ⟨7943,by decide⟩) (atomRight ⟨7943,by decide⟩) := by
  have hs : atomSpan ⟨7943,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7943,by decide⟩ = (⟨27879631,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7943,by decide⟩ = (⟨7351183,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7943_0_0j0
  · exact n7943_0_0j1
  · exact n7943_0_0j2
  · exact n7943_0_0j3
  · exact n7943_0_0j4
  · exact n7943_0_0j5
  · exact n7943_0_0j6
  · exact n7943_0_0j7
  · exact n7943_0_0j8
  · exact n7943_0_0j9
  · exact n7943_0_0j10
private theorem n7944_0_0j0 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7944_0_0v (by simp) n7944_0_0t0
private theorem n7944_0_0j1 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7944_0_0v (by simp) n7944_0_0t1
private theorem n7944_0_0j2 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7944_0_0v (by simp) n7944_0_0t2
private theorem n7944_0_0j3 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7944_0_0v (by simp) n7944_0_0t3
private theorem n7944_0_0j5 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7944_0_0v (by simp) n7944_0_0t5
private theorem n7944_0_0j6 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7944_0_0v (fun _ => activeSpan132) n7944_0_0t6
private theorem n7944_0_0j7 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7944_0_0v (by simp) n7944_0_0t7
private theorem n7944_0_0j8 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7944_0_0v (by simp) n7944_0_0t8
private theorem n7944_0_0j9 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7944_0_0v (by simp) n7944_0_0t9
private theorem n7944_0_0j4 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7944_valid endpointValue7945_valid endpointPass7944_4
private theorem n7944_0_0j10 : SpanFeatureComponent (atomOwner ⟨7944,by decide⟩) 132 (⟨7351183,11059200,by decide,by decide⟩ : ℚ) (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7944_valid endpointValue7945_valid endpointPass7944_10
theorem atomReplay7944 : Numerics.SpanFeatureBounds (atomOwner ⟨7944,by decide⟩) (atomSpan ⟨7944,by decide⟩) (atomLeft ⟨7944,by decide⟩) (atomRight ⟨7944,by decide⟩) := by
  have hs : atomSpan ⟨7944,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7944,by decide⟩ = (⟨7351183,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7944,by decide⟩ = (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7944_0_0j0
  · exact n7944_0_0j1
  · exact n7944_0_0j2
  · exact n7944_0_0j3
  · exact n7944_0_0j4
  · exact n7944_0_0j5
  · exact n7944_0_0j6
  · exact n7944_0_0j7
  · exact n7944_0_0j8
  · exact n7944_0_0j9
  · exact n7944_0_0j10
private theorem n7945_0_0j0 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7945_0_0v (by simp) n7945_0_0t0
private theorem n7945_0_0j1 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7945_0_0v (by simp) n7945_0_0t1
private theorem n7945_0_0j2 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7945_0_0v (by simp) n7945_0_0t2
private theorem n7945_0_0j3 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7945_0_0v (by simp) n7945_0_0t3
private theorem n7945_0_0j5 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7945_0_0v (by simp) n7945_0_0t5
private theorem n7945_0_0j6 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7945_0_0v (fun _ => activeSpan132) n7945_0_0t6
private theorem n7945_0_0j7 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7945_0_0v (by simp) n7945_0_0t7
private theorem n7945_0_0j8 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7945_0_0v (by simp) n7945_0_0t8
private theorem n7945_0_0j9 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7945_0_0v (by simp) n7945_0_0t9
private theorem n7945_0_0j4 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7945_valid endpointValue7946_valid endpointPass7945_4
private theorem n7945_0_0j10 : SpanFeatureComponent (atomOwner ⟨7945,by decide⟩) 132 (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) (⟨17425529,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7945_valid endpointValue7946_valid endpointPass7945_10
theorem atomReplay7945 : Numerics.SpanFeatureBounds (atomOwner ⟨7945,by decide⟩) (atomSpan ⟨7945,by decide⟩) (atomLeft ⟨7945,by decide⟩) (atomRight ⟨7945,by decide⟩) := by
  have hs : atomSpan ⟨7945,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7945,by decide⟩ = (⟨3763860391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7945,by decide⟩ = (⟨17425529,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7945_0_0j0
  · exact n7945_0_0j1
  · exact n7945_0_0j2
  · exact n7945_0_0j3
  · exact n7945_0_0j4
  · exact n7945_0_0j5
  · exact n7945_0_0j6
  · exact n7945_0_0j7
  · exact n7945_0_0j8
  · exact n7945_0_0j9
  · exact n7945_0_0j10
private theorem n7946_0_0j0 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7946_0_0v (by simp) n7946_0_0t0
private theorem n7946_0_0j1 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7946_0_0v (by simp) n7946_0_0t1
private theorem n7946_0_0j2 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7946_0_0v (by simp) n7946_0_0t2
private theorem n7946_0_0j3 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7946_0_0v (by simp) n7946_0_0t3
private theorem n7946_0_0j5 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7946_0_0v (by simp) n7946_0_0t5
private theorem n7946_0_0j6 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7946_0_0v (fun _ => activeSpan132) n7946_0_0t6
private theorem n7946_0_0j7 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7946_0_0v (by simp) n7946_0_0t7
private theorem n7946_0_0j8 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7946_0_0v (by simp) n7946_0_0t8
private theorem n7946_0_0j9 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7946_0_0v (by simp) n7946_0_0t9
private theorem n7946_0_0j4 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7946_valid endpointValue7947_valid endpointPass7946_4
private theorem n7946_0_0j10 : SpanFeatureComponent (atomOwner ⟨7946,by decide⟩) 132 (⟨17425529,26214400,by decide,by decide⟩ : ℚ) (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7946_valid endpointValue7947_valid endpointPass7946_10
theorem atomReplay7946 : Numerics.SpanFeatureBounds (atomOwner ⟨7946,by decide⟩) (atomSpan ⟨7946,by decide⟩) (atomLeft ⟨7946,by decide⟩) (atomRight ⟨7946,by decide⟩) := by
  have hs : atomSpan ⟨7946,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7946,by decide⟩ = (⟨17425529,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7946,by decide⟩ = (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7946_0_0j0
  · exact n7946_0_0j1
  · exact n7946_0_0j2
  · exact n7946_0_0j3
  · exact n7946_0_0j4
  · exact n7946_0_0j5
  · exact n7946_0_0j6
  · exact n7946_0_0j7
  · exact n7946_0_0j8
  · exact n7946_0_0j9
  · exact n7946_0_0j10
private theorem n7947_0_0j0 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7947_0_0v (by simp) n7947_0_0t0
private theorem n7947_0_0j1 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7947_0_0v (by simp) n7947_0_0t1
private theorem n7947_0_0j2 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7947_0_0v (by simp) n7947_0_0t2
private theorem n7947_0_0j3 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7947_0_0v (by simp) n7947_0_0t3
private theorem n7947_0_0j5 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7947_0_0v (by simp) n7947_0_0t5
private theorem n7947_0_0j6 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7947_0_0v (fun _ => activeSpan132) n7947_0_0t6
private theorem n7947_0_0j7 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7947_0_0v (by simp) n7947_0_0t7
private theorem n7947_0_0j8 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7947_0_0v (by simp) n7947_0_0t8
private theorem n7947_0_0j9 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7947_0_0v (by simp) n7947_0_0t9
private theorem n7947_0_0j4 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7947_valid endpointValue7948_valid endpointPass7947_4
private theorem n7947_0_0j10 : SpanFeatureComponent (atomOwner ⟨7947,by decide⟩) 132 (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) (⟨11762561,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7947_valid endpointValue7948_valid endpointPass7947_10
theorem atomReplay7947 : Numerics.SpanFeatureBounds (atomOwner ⟨7947,by decide⟩) (atomSpan ⟨7947,by decide⟩) (atomLeft ⟨7947,by decide⟩) (atomRight ⟨7947,by decide⟩) := by
  have hs : atomSpan ⟨7947,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7947,by decide⟩ = (⟨3763967309,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7947,by decide⟩ = (⟨11762561,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7947_0_0j0
  · exact n7947_0_0j1
  · exact n7947_0_0j2
  · exact n7947_0_0j3
  · exact n7947_0_0j4
  · exact n7947_0_0j5
  · exact n7947_0_0j6
  · exact n7947_0_0j7
  · exact n7947_0_0j8
  · exact n7947_0_0j9
  · exact n7947_0_0j10
private theorem n7948_0_0j0 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7948_0_0v (by simp) n7948_0_0t0
private theorem n7948_0_0j1 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7948_0_0v (by simp) n7948_0_0t1
private theorem n7948_0_0j2 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7948_0_0v (by simp) n7948_0_0t2
private theorem n7948_0_0j3 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7948_0_0v (by simp) n7948_0_0t3
private theorem n7948_0_0j5 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7948_0_0v (by simp) n7948_0_0t5
private theorem n7948_0_0j6 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7948_0_0v (fun _ => activeSpan132) n7948_0_0t6
private theorem n7948_0_0j7 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7948_0_0v (by simp) n7948_0_0t7
private theorem n7948_0_0j8 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7948_0_0v (by simp) n7948_0_0t8
private theorem n7948_0_0j9 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7948_0_0v (by simp) n7948_0_0t9
private theorem n7948_0_0j4 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7948_valid endpointValue7949_valid endpointPass7948_4
private theorem n7948_0_0j10 : SpanFeatureComponent (atomOwner ⟨7948,by decide⟩) 132 (⟨11762561,17694720,by decide,by decide⟩ : ℚ) (⟨139410033,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7948_valid endpointValue7949_valid endpointPass7948_10
theorem atomReplay7948 : Numerics.SpanFeatureBounds (atomOwner ⟨7948,by decide⟩) (atomSpan ⟨7948,by decide⟩) (atomLeft ⟨7948,by decide⟩) (atomRight ⟨7948,by decide⟩) := by
  have hs : atomSpan ⟨7948,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7948,by decide⟩ = (⟨11762561,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7948,by decide⟩ = (⟨139410033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7948_0_0j0
  · exact n7948_0_0j1
  · exact n7948_0_0j2
  · exact n7948_0_0j3
  · exact n7948_0_0j4
  · exact n7948_0_0j5
  · exact n7948_0_0j6
  · exact n7948_0_0j7
  · exact n7948_0_0j8
  · exact n7948_0_0j9
  · exact n7948_0_0j10
private theorem n7949_0_0j0 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7949_0_0v (by simp) n7949_0_0t0
private theorem n7949_0_0j1 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7949_0_0v (by simp) n7949_0_0t1
private theorem n7949_0_0j2 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7949_0_0v (by simp) n7949_0_0t2
private theorem n7949_0_0j3 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7949_0_0v (by simp) n7949_0_0t3
private theorem n7949_0_0j5 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7949_0_0v (by simp) n7949_0_0t5
private theorem n7949_0_0j6 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7949_0_0v (fun _ => activeSpan132) n7949_0_0t6
private theorem n7949_0_0j7 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7949_0_0v (by simp) n7949_0_0t7
private theorem n7949_0_0j8 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7949_0_0v (by simp) n7949_0_0t8
private theorem n7949_0_0j9 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7949_0_0v (by simp) n7949_0_0t9
private theorem n7949_0_0j4 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7949_valid endpointValue7950_valid endpointPass7949_4
private theorem n7949_0_0j10 : SpanFeatureComponent (atomOwner ⟨7949,by decide⟩) 132 (⟨139410033,209715200,by decide,by decide⟩ : ℚ) (⟨470515177,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7949_valid endpointValue7950_valid endpointPass7949_10
theorem atomReplay7949 : Numerics.SpanFeatureBounds (atomOwner ⟨7949,by decide⟩) (atomSpan ⟨7949,by decide⟩) (atomLeft ⟨7949,by decide⟩) (atomRight ⟨7949,by decide⟩) := by
  have hs : atomSpan ⟨7949,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7949,by decide⟩ = (⟨139410033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7949,by decide⟩ = (⟨470515177,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7949_0_0j0
  · exact n7949_0_0j1
  · exact n7949_0_0j2
  · exact n7949_0_0j3
  · exact n7949_0_0j4
  · exact n7949_0_0j5
  · exact n7949_0_0j6
  · exact n7949_0_0j7
  · exact n7949_0_0j8
  · exact n7949_0_0j9
  · exact n7949_0_0j10
private theorem n7950_0_0j0 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7950_0_0v (by simp) n7950_0_0t0
private theorem n7950_0_0j1 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7950_0_0v (by simp) n7950_0_0t1
private theorem n7950_0_0j2 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7950_0_0v (by simp) n7950_0_0t2
private theorem n7950_0_0j3 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7950_0_0v (by simp) n7950_0_0t3
private theorem n7950_0_0j5 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7950_0_0v (by simp) n7950_0_0t5
private theorem n7950_0_0j6 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7950_0_0v (fun _ => activeSpan132) n7950_0_0t6
private theorem n7950_0_0j7 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7950_0_0v (by simp) n7950_0_0t7
private theorem n7950_0_0j8 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7950_0_0v (by simp) n7950_0_0t8
private theorem n7950_0_0j9 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7950_0_0v (by simp) n7950_0_0t9
private theorem n7950_0_0j4 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7950_valid endpointValue7951_valid endpointPass7950_4
private theorem n7950_0_0j10 : SpanFeatureComponent (atomOwner ⟨7950,by decide⟩) 132 (⟨470515177,707788800,by decide,by decide⟩ : ℚ) (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7950_valid endpointValue7951_valid endpointPass7950_10
theorem atomReplay7950 : Numerics.SpanFeatureBounds (atomOwner ⟨7950,by decide⟩) (atomSpan ⟨7950,by decide⟩) (atomLeft ⟨7950,by decide⟩) (atomRight ⟨7950,by decide⟩) := by
  have hs : atomSpan ⟨7950,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7950,by decide⟩ = (⟨470515177,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7950,by decide⟩ = (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7950_0_0j0
  · exact n7950_0_0j1
  · exact n7950_0_0j2
  · exact n7950_0_0j3
  · exact n7950_0_0j4
  · exact n7950_0_0j5
  · exact n7950_0_0j6
  · exact n7950_0_0j7
  · exact n7950_0_0j8
  · exact n7950_0_0j9
  · exact n7950_0_0j10
private theorem n7951_0_0j0 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7951_0_0v (by simp) n7951_0_0t0
private theorem n7951_0_0j1 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7951_0_0v (by simp) n7951_0_0t1
private theorem n7951_0_0j2 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7951_0_0v (by simp) n7951_0_0t2
private theorem n7951_0_0j3 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7951_0_0v (by simp) n7951_0_0t3
private theorem n7951_0_0j5 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7951_0_0v (by simp) n7951_0_0t5
private theorem n7951_0_0j6 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7951_0_0v (fun _ => activeSpan132) n7951_0_0t6
private theorem n7951_0_0j7 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7951_0_0v (by simp) n7951_0_0t7
private theorem n7951_0_0j8 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7951_0_0v (by simp) n7951_0_0t8
private theorem n7951_0_0j9 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7951_0_0v (by simp) n7951_0_0t9
private theorem n7951_0_0j4 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7951_valid endpointValue7952_valid endpointPass7951_4
private theorem n7951_0_0j10 : SpanFeatureComponent (atomOwner ⟨7951,by decide⟩) 132 (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) (⟨34037,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7951_valid endpointValue7952_valid endpointPass7951_10
theorem atomReplay7951 : Numerics.SpanFeatureBounds (atomOwner ⟨7951,by decide⟩) (atomSpan ⟨7951,by decide⟩) (atomLeft ⟨7951,by decide⟩) (atomRight ⟨7951,by decide⟩) := by
  have hs : atomSpan ⟨7951,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7951,by decide⟩ = (⟨3764171089,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7951,by decide⟩ = (⟨34037,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7951_0_0j0
  · exact n7951_0_0j1
  · exact n7951_0_0j2
  · exact n7951_0_0j3
  · exact n7951_0_0j4
  · exact n7951_0_0j5
  · exact n7951_0_0j6
  · exact n7951_0_0j7
  · exact n7951_0_0j8
  · exact n7951_0_0j9
  · exact n7951_0_0j10
private theorem n7952_0_0j0 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7952_0_0v (by simp) n7952_0_0t0
private theorem n7952_0_0j1 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7952_0_0v (by simp) n7952_0_0t1
private theorem n7952_0_0j2 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7952_0_0v (by simp) n7952_0_0t2
private theorem n7952_0_0j3 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7952_0_0v (by simp) n7952_0_0t3
private theorem n7952_0_0j5 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7952_0_0v (by simp) n7952_0_0t5
private theorem n7952_0_0j6 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7952_0_0v (fun _ => activeSpan132) n7952_0_0t6
private theorem n7952_0_0j7 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7952_0_0v (by simp) n7952_0_0t7
private theorem n7952_0_0j8 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7952_0_0v (by simp) n7952_0_0t8
private theorem n7952_0_0j9 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7952_0_0v (by simp) n7952_0_0t9
private theorem n7952_0_0j4 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7952_valid endpointValue7953_valid endpointPass7952_4
private theorem n7952_0_0j10 : SpanFeatureComponent (atomOwner ⟨7952,by decide⟩) 132 (⟨34037,51200,by decide,by decide⟩ : ℚ) (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7952_valid endpointValue7953_valid endpointPass7952_10
theorem atomReplay7952 : Numerics.SpanFeatureBounds (atomOwner ⟨7952,by decide⟩) (atomSpan ⟨7952,by decide⟩) (atomLeft ⟨7952,by decide⟩) (atomRight ⟨7952,by decide⟩) := by
  have hs : atomSpan ⟨7952,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7952,by decide⟩ = (⟨34037,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7952,by decide⟩ = (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7952_0_0j0
  · exact n7952_0_0j1
  · exact n7952_0_0j2
  · exact n7952_0_0j3
  · exact n7952_0_0j4
  · exact n7952_0_0j5
  · exact n7952_0_0j6
  · exact n7952_0_0j7
  · exact n7952_0_0j8
  · exact n7952_0_0j9
  · exact n7952_0_0j10
private theorem n7953_0_0j0 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7953_0_0v (by simp) n7953_0_0t0
private theorem n7953_0_0j1 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7953_0_0v (by simp) n7953_0_0t1
private theorem n7953_0_0j2 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7953_0_0v (by simp) n7953_0_0t2
private theorem n7953_0_0j3 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7953_0_0v (by simp) n7953_0_0t3
private theorem n7953_0_0j5 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7953_0_0v (by simp) n7953_0_0t5
private theorem n7953_0_0j6 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7953_0_0v (fun _ => activeSpan132) n7953_0_0t6
private theorem n7953_0_0j7 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7953_0_0v (by simp) n7953_0_0t7
private theorem n7953_0_0j8 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7953_0_0v (by simp) n7953_0_0t8
private theorem n7953_0_0j9 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7953_0_0v (by simp) n7953_0_0t9
private theorem n7953_0_0j4 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7953_valid endpointValue7954_valid endpointPass7953_4
private theorem n7953_0_0j10 : SpanFeatureComponent (atomOwner ⟨7953,by decide⟩) 132 (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) (⟨470539367,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7953_valid endpointValue7954_valid endpointPass7953_10
theorem atomReplay7953 : Numerics.SpanFeatureBounds (atomOwner ⟨7953,by decide⟩) (atomSpan ⟨7953,by decide⟩) (atomLeft ⟨7953,by decide⟩) (atomRight ⟨7953,by decide⟩) := by
  have hs : atomSpan ⟨7953,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7953,by decide⟩ = (⟨752853571,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7953,by decide⟩ = (⟨470539367,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7953_0_0j0
  · exact n7953_0_0j1
  · exact n7953_0_0j2
  · exact n7953_0_0j3
  · exact n7953_0_0j4
  · exact n7953_0_0j5
  · exact n7953_0_0j6
  · exact n7953_0_0j7
  · exact n7953_0_0j8
  · exact n7953_0_0j9
  · exact n7953_0_0j10
private theorem n7954_0_0j0 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7954_0_0v (by simp) n7954_0_0t0
private theorem n7954_0_0j1 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7954_0_0v (by simp) n7954_0_0t1
private theorem n7954_0_0j2 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7954_0_0v (by simp) n7954_0_0t2
private theorem n7954_0_0j3 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7954_0_0v (by simp) n7954_0_0t3
private theorem n7954_0_0j5 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7954_0_0v (by simp) n7954_0_0t5
private theorem n7954_0_0j6 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7954_0_0v (fun _ => activeSpan132) n7954_0_0t6
private theorem n7954_0_0j7 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7954_0_0v (by simp) n7954_0_0t7
private theorem n7954_0_0j8 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7954_0_0v (by simp) n7954_0_0t8
private theorem n7954_0_0j9 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7954_0_0v (by simp) n7954_0_0t9
private theorem n7954_0_0j4 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7954_valid endpointValue7955_valid endpointPass7954_4
private theorem n7954_0_0j10 : SpanFeatureComponent (atomOwner ⟨7954,by decide⟩) 132 (⟨470539367,707788800,by decide,by decide⟩ : ℚ) (⟨139420783,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7954_valid endpointValue7955_valid endpointPass7954_10
theorem atomReplay7954 : Numerics.SpanFeatureBounds (atomOwner ⟨7954,by decide⟩) (atomSpan ⟨7954,by decide⟩) (atomLeft ⟨7954,by decide⟩) (atomRight ⟨7954,by decide⟩) := by
  have hs : atomSpan ⟨7954,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7954,by decide⟩ = (⟨470539367,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7954,by decide⟩ = (⟨139420783,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7954_0_0j0
  · exact n7954_0_0j1
  · exact n7954_0_0j2
  · exact n7954_0_0j3
  · exact n7954_0_0j4
  · exact n7954_0_0j5
  · exact n7954_0_0j6
  · exact n7954_0_0j7
  · exact n7954_0_0j8
  · exact n7954_0_0j9
  · exact n7954_0_0j10
private theorem n7955_0_0j0 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7955_0_0v (by simp) n7955_0_0t0
private theorem n7955_0_0j1 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7955_0_0v (by simp) n7955_0_0t1
private theorem n7955_0_0j2 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7955_0_0v (by simp) n7955_0_0t2
private theorem n7955_0_0j3 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7955_0_0v (by simp) n7955_0_0t3
private theorem n7955_0_0j5 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7955_0_0v (by simp) n7955_0_0t5
private theorem n7955_0_0j6 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7955_0_0v (fun _ => activeSpan132) n7955_0_0t6
private theorem n7955_0_0j7 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7955_0_0v (by simp) n7955_0_0t7
private theorem n7955_0_0j8 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7955_0_0v (by simp) n7955_0_0t8
private theorem n7955_0_0j9 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7955_0_0v (by simp) n7955_0_0t9
private theorem n7955_0_0j4 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7955_valid endpointValue7956_valid endpointPass7955_4
private theorem n7955_0_0j10 : SpanFeatureComponent (atomOwner ⟨7955,by decide⟩) 132 (⟨139420783,209715200,by decide,by decide⟩ : ℚ) (⟨58818851,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7955_valid endpointValue7956_valid endpointPass7955_10
theorem atomReplay7955 : Numerics.SpanFeatureBounds (atomOwner ⟨7955,by decide⟩) (atomSpan ⟨7955,by decide⟩) (atomLeft ⟨7955,by decide⟩) (atomRight ⟨7955,by decide⟩) := by
  have hs : atomSpan ⟨7955,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7955,by decide⟩ = (⟨139420783,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7955,by decide⟩ = (⟨58818851,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7955_0_0j0
  · exact n7955_0_0j1
  · exact n7955_0_0j2
  · exact n7955_0_0j3
  · exact n7955_0_0j4
  · exact n7955_0_0j5
  · exact n7955_0_0j6
  · exact n7955_0_0j7
  · exact n7955_0_0j8
  · exact n7955_0_0j9
  · exact n7955_0_0j10
private theorem n7956_0_0j0 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7956_0_0v (by simp) n7956_0_0t0
private theorem n7956_0_0j1 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7956_0_0v (by simp) n7956_0_0t1
private theorem n7956_0_0j2 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7956_0_0v (by simp) n7956_0_0t2
private theorem n7956_0_0j3 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7956_0_0v (by simp) n7956_0_0t3
private theorem n7956_0_0j5 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7956_0_0v (by simp) n7956_0_0t5
private theorem n7956_0_0j6 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7956_0_0v (fun _ => activeSpan132) n7956_0_0t6
private theorem n7956_0_0j7 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7956_0_0v (by simp) n7956_0_0t7
private theorem n7956_0_0j8 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7956_0_0v (by simp) n7956_0_0t8
private theorem n7956_0_0j9 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7956_0_0v (by simp) n7956_0_0t9
private theorem n7956_0_0j4 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7956_valid endpointValue7957_valid endpointPass7956_4
private theorem n7956_0_0j10 : SpanFeatureComponent (atomOwner ⟨7956,by decide⟩) 132 (⟨58818851,88473600,by decide,by decide⟩ : ℚ) (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7956_valid endpointValue7957_valid endpointPass7956_10
theorem atomReplay7956 : Numerics.SpanFeatureBounds (atomOwner ⟨7956,by decide⟩) (atomSpan ⟨7956,by decide⟩) (atomLeft ⟨7956,by decide⟩) (atomRight ⟨7956,by decide⟩) := by
  have hs : atomSpan ⟨7956,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7956,by decide⟩ = (⟨58818851,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7956,by decide⟩ = (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7956_0_0j0
  · exact n7956_0_0j1
  · exact n7956_0_0j2
  · exact n7956_0_0j3
  · exact n7956_0_0j4
  · exact n7956_0_0j5
  · exact n7956_0_0j6
  · exact n7956_0_0j7
  · exact n7956_0_0j8
  · exact n7956_0_0j9
  · exact n7956_0_0j10
private theorem n7957_0_0j0 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7957_0_0v (by simp) n7957_0_0t0
private theorem n7957_0_0j1 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7957_0_0v (by simp) n7957_0_0t1
private theorem n7957_0_0j2 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7957_0_0v (by simp) n7957_0_0t2
private theorem n7957_0_0j3 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7957_0_0v (by simp) n7957_0_0t3
private theorem n7957_0_0j5 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7957_0_0v (by simp) n7957_0_0t5
private theorem n7957_0_0j6 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7957_0_0v (fun _ => activeSpan132) n7957_0_0t6
private theorem n7957_0_0j7 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7957_0_0v (by simp) n7957_0_0t7
private theorem n7957_0_0j8 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7957_0_0v (by simp) n7957_0_0t8
private theorem n7957_0_0j9 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7957_0_0v (by simp) n7957_0_0t9
private theorem n7957_0_0j4 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7957_valid endpointValue7958_valid endpointPass7957_4
private theorem n7957_0_0j10 : SpanFeatureComponent (atomOwner ⟨7957,by decide⟩) 132 (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) (⟨3485643,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7957_valid endpointValue7958_valid endpointPass7957_10
theorem atomReplay7957 : Numerics.SpanFeatureBounds (atomOwner ⟨7957,by decide⟩) (atomSpan ⟨7957,by decide⟩) (atomLeft ⟨7957,by decide⟩) (atomRight ⟨7957,by decide⟩) := by
  have hs : atomSpan ⟨7957,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7957,by decide⟩ = (⟨3764450899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7957,by decide⟩ = (⟨3485643,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7957_0_0j0
  · exact n7957_0_0j1
  · exact n7957_0_0j2
  · exact n7957_0_0j3
  · exact n7957_0_0j4
  · exact n7957_0_0j5
  · exact n7957_0_0j6
  · exact n7957_0_0j7
  · exact n7957_0_0j8
  · exact n7957_0_0j9
  · exact n7957_0_0j10
private theorem n7958_0_0j0 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7958_0_0v (by simp) n7958_0_0t0
private theorem n7958_0_0j1 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7958_0_0v (by simp) n7958_0_0t1
private theorem n7958_0_0j2 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7958_0_0v (by simp) n7958_0_0t2
private theorem n7958_0_0j3 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7958_0_0v (by simp) n7958_0_0t3
private theorem n7958_0_0j5 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7958_0_0v (by simp) n7958_0_0t5
private theorem n7958_0_0j6 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7958_0_0v (fun _ => activeSpan132) n7958_0_0t6
private theorem n7958_0_0j7 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7958_0_0v (by simp) n7958_0_0t7
private theorem n7958_0_0j8 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7958_0_0v (by simp) n7958_0_0t8
private theorem n7958_0_0j9 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7958_0_0v (by simp) n7958_0_0t9
private theorem n7958_0_0j4 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7958_valid endpointValue7959_valid endpointPass7958_4
private theorem n7958_0_0j10 : SpanFeatureComponent (atomOwner ⟨7958,by decide⟩) 132 (⟨3485643,5242880,by decide,by decide⟩ : ℚ) (⟨7352693,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7958_valid endpointValue7959_valid endpointPass7958_10
theorem atomReplay7958 : Numerics.SpanFeatureBounds (atomOwner ⟨7958,by decide⟩) (atomSpan ⟨7958,by decide⟩) (atomLeft ⟨7958,by decide⟩) (atomRight ⟨7958,by decide⟩) := by
  have hs : atomSpan ⟨7958,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7958,by decide⟩ = (⟨3485643,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7958,by decide⟩ = (⟨7352693,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7958_0_0j0
  · exact n7958_0_0j1
  · exact n7958_0_0j2
  · exact n7958_0_0j3
  · exact n7958_0_0j4
  · exact n7958_0_0j5
  · exact n7958_0_0j6
  · exact n7958_0_0j7
  · exact n7958_0_0j8
  · exact n7958_0_0j9
  · exact n7958_0_0j10
private theorem n7959_0_0j0 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7959_0_0v (by simp) n7959_0_0t0
private theorem n7959_0_0j1 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7959_0_0v (by simp) n7959_0_0t1
private theorem n7959_0_0j2 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7959_0_0v (by simp) n7959_0_0t2
private theorem n7959_0_0j3 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7959_0_0v (by simp) n7959_0_0t3
private theorem n7959_0_0j5 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7959_0_0v (by simp) n7959_0_0t5
private theorem n7959_0_0j6 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7959_0_0v (fun _ => activeSpan132) n7959_0_0t6
private theorem n7959_0_0j7 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7959_0_0v (by simp) n7959_0_0t7
private theorem n7959_0_0j8 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7959_0_0v (by simp) n7959_0_0t8
private theorem n7959_0_0j9 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7959_0_0v (by simp) n7959_0_0t9
private theorem n7959_0_0j4 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7959_valid endpointValue7960_valid endpointPass7959_4
private theorem n7959_0_0j10 : SpanFeatureComponent (atomOwner ⟨7959,by decide⟩) 132 (⟨7352693,11059200,by decide,by decide⟩ : ℚ) (⟨470582443,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7959_valid endpointValue7960_valid endpointPass7959_10
theorem atomReplay7959 : Numerics.SpanFeatureBounds (atomOwner ⟨7959,by decide⟩) (atomSpan ⟨7959,by decide⟩) (atomLeft ⟨7959,by decide⟩) (atomRight ⟨7959,by decide⟩) := by
  have hs : atomSpan ⟨7959,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7959,by decide⟩ = (⟨7352693,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7959,by decide⟩ = (⟨470582443,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7959_0_0j0
  · exact n7959_0_0j1
  · exact n7959_0_0j2
  · exact n7959_0_0j3
  · exact n7959_0_0j4
  · exact n7959_0_0j5
  · exact n7959_0_0j6
  · exact n7959_0_0j7
  · exact n7959_0_0j8
  · exact n7959_0_0j9
  · exact n7959_0_0j10
private theorem n7960_0_0j0 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7960_0_0v (by simp) n7960_0_0t0
private theorem n7960_0_0j1 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7960_0_0v (by simp) n7960_0_0t1
private theorem n7960_0_0j2 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7960_0_0v (by simp) n7960_0_0t2
private theorem n7960_0_0j3 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7960_0_0v (by simp) n7960_0_0t3
private theorem n7960_0_0j5 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7960_0_0v (by simp) n7960_0_0t5
private theorem n7960_0_0j6 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7960_0_0v (fun _ => activeSpan132) n7960_0_0t6
private theorem n7960_0_0j7 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7960_0_0v (by simp) n7960_0_0t7
private theorem n7960_0_0j8 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7960_0_0v (by simp) n7960_0_0t8
private theorem n7960_0_0j9 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7960_0_0v (by simp) n7960_0_0t9
private theorem n7960_0_0j4 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7960_valid endpointValue7961_valid endpointPass7960_4
private theorem n7960_0_0j10 : SpanFeatureComponent (atomOwner ⟨7960,by decide⟩) 132 (⟨470582443,707788800,by decide,by decide⟩ : ℚ) (⟨2178667,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7960_valid endpointValue7961_valid endpointPass7960_10
theorem atomReplay7960 : Numerics.SpanFeatureBounds (atomOwner ⟨7960,by decide⟩) (atomSpan ⟨7960,by decide⟩) (atomLeft ⟨7960,by decide⟩) (atomRight ⟨7960,by decide⟩) := by
  have hs : atomSpan ⟨7960,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7960,by decide⟩ = (⟨470582443,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7960,by decide⟩ = (⟨2178667,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7960_0_0j0
  · exact n7960_0_0j1
  · exact n7960_0_0j2
  · exact n7960_0_0j3
  · exact n7960_0_0j4
  · exact n7960_0_0j5
  · exact n7960_0_0j6
  · exact n7960_0_0j7
  · exact n7960_0_0j8
  · exact n7960_0_0j9
  · exact n7960_0_0j10
private theorem n7961_0_0j0 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7961_0_0v (by simp) n7961_0_0t0
private theorem n7961_0_0j1 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7961_0_0v (by simp) n7961_0_0t1
private theorem n7961_0_0j2 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7961_0_0v (by simp) n7961_0_0t2
private theorem n7961_0_0j3 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7961_0_0v (by simp) n7961_0_0t3
private theorem n7961_0_0j5 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7961_0_0v (by simp) n7961_0_0t5
private theorem n7961_0_0j6 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7961_0_0v (fun _ => activeSpan132) n7961_0_0t6
private theorem n7961_0_0j7 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7961_0_0v (by simp) n7961_0_0t7
private theorem n7961_0_0j8 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7961_0_0v (by simp) n7961_0_0t8
private theorem n7961_0_0j9 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7961_0_0v (by simp) n7961_0_0t9
private theorem n7961_0_0j4 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7961_valid endpointValue7962_valid endpointPass7961_4
private theorem n7961_0_0j10 : SpanFeatureComponent (atomOwner ⟨7961,by decide⟩) 132 (⟨2178667,3276800,by decide,by decide⟩ : ℚ) (⟨470601233,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7961_valid endpointValue7962_valid endpointPass7961_10
theorem atomReplay7961 : Numerics.SpanFeatureBounds (atomOwner ⟨7961,by decide⟩) (atomSpan ⟨7961,by decide⟩) (atomLeft ⟨7961,by decide⟩) (atomRight ⟨7961,by decide⟩) := by
  have hs : atomSpan ⟨7961,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7961,by decide⟩ = (⟨2178667,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7961,by decide⟩ = (⟨470601233,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7961_0_0j0
  · exact n7961_0_0j1
  · exact n7961_0_0j2
  · exact n7961_0_0j3
  · exact n7961_0_0j4
  · exact n7961_0_0j5
  · exact n7961_0_0j6
  · exact n7961_0_0j7
  · exact n7961_0_0j8
  · exact n7961_0_0j9
  · exact n7961_0_0j10
private theorem n7962_0_0j0 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7962_0_0v (by simp) n7962_0_0t0
private theorem n7962_0_0j1 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7962_0_0v (by simp) n7962_0_0t1
private theorem n7962_0_0j2 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7962_0_0v (by simp) n7962_0_0t2
private theorem n7962_0_0j3 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7962_0_0v (by simp) n7962_0_0t3
private theorem n7962_0_0j5 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7962_0_0v (by simp) n7962_0_0t5
private theorem n7962_0_0j6 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7962_0_0v (fun _ => activeSpan132) n7962_0_0t6
private theorem n7962_0_0j7 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7962_0_0v (by simp) n7962_0_0t7
private theorem n7962_0_0j8 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7962_0_0v (by simp) n7962_0_0t8
private theorem n7962_0_0j9 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7962_0_0v (by simp) n7962_0_0t9
private theorem n7962_0_0j4 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7962_valid endpointValue7963_valid endpointPass7962_4
private theorem n7962_0_0j10 : SpanFeatureComponent (atomOwner ⟨7962,by decide⟩) 132 (⟨470601233,707788800,by decide,by decide⟩ : ℚ) (⟨22979,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7962_valid endpointValue7963_valid endpointPass7962_10
theorem atomReplay7962 : Numerics.SpanFeatureBounds (atomOwner ⟨7962,by decide⟩) (atomSpan ⟨7962,by decide⟩) (atomLeft ⟨7962,by decide⟩) (atomRight ⟨7962,by decide⟩) := by
  have hs : atomSpan ⟨7962,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7962,by decide⟩ = (⟨470601233,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7962,by decide⟩ = (⟨22979,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7962_0_0j0
  · exact n7962_0_0j1
  · exact n7962_0_0j2
  · exact n7962_0_0j3
  · exact n7962_0_0j4
  · exact n7962_0_0j5
  · exact n7962_0_0j6
  · exact n7962_0_0j7
  · exact n7962_0_0j8
  · exact n7962_0_0j9
  · exact n7962_0_0j10
private theorem n7963_0_0j0 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7963_0_0v (by simp) n7963_0_0t0
private theorem n7963_0_0j1 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7963_0_0v (by simp) n7963_0_0t1
private theorem n7963_0_0j2 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7963_0_0v (by simp) n7963_0_0t2
private theorem n7963_0_0j3 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7963_0_0v (by simp) n7963_0_0t3
private theorem n7963_0_0j5 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7963_0_0v (by simp) n7963_0_0t5
private theorem n7963_0_0j6 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7963_0_0v (fun _ => activeSpan132) n7963_0_0t6
private theorem n7963_0_0j7 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7963_0_0v (by simp) n7963_0_0t7
private theorem n7963_0_0j8 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7963_0_0v (by simp) n7963_0_0t8
private theorem n7963_0_0j9 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7963_0_0v (by simp) n7963_0_0t9
private theorem n7963_0_0j4 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7963_valid endpointValue7964_valid endpointPass7963_4
private theorem n7963_0_0j10 : SpanFeatureComponent (atomOwner ⟨7963,by decide⟩) 132 (⟨22979,34560,by decide,by decide⟩ : ℚ) (⟨17430301,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7963_valid endpointValue7964_valid endpointPass7963_10
theorem atomReplay7963 : Numerics.SpanFeatureBounds (atomOwner ⟨7963,by decide⟩) (atomSpan ⟨7963,by decide⟩) (atomLeft ⟨7963,by decide⟩) (atomRight ⟨7963,by decide⟩) := by
  have hs : atomSpan ⟨7963,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7963,by decide⟩ = (⟨22979,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7963,by decide⟩ = (⟨17430301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7963_0_0j0
  · exact n7963_0_0j1
  · exact n7963_0_0j2
  · exact n7963_0_0j3
  · exact n7963_0_0j4
  · exact n7963_0_0j5
  · exact n7963_0_0j6
  · exact n7963_0_0j7
  · exact n7963_0_0j8
  · exact n7963_0_0j9
  · exact n7963_0_0j10
private theorem n7964_0_0j0 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7964_0_0v (by simp) n7964_0_0t0
private theorem n7964_0_0j1 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7964_0_0v (by simp) n7964_0_0t1
private theorem n7964_0_0j2 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7964_0_0v (by simp) n7964_0_0t2
private theorem n7964_0_0j3 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7964_0_0v (by simp) n7964_0_0t3
private theorem n7964_0_0j5 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7964_0_0v (by simp) n7964_0_0t5
private theorem n7964_0_0j6 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7964_0_0v (fun _ => activeSpan132) n7964_0_0t6
private theorem n7964_0_0j7 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7964_0_0v (by simp) n7964_0_0t7
private theorem n7964_0_0j8 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7964_0_0v (by simp) n7964_0_0t8
private theorem n7964_0_0j9 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7964_0_0v (by simp) n7964_0_0t9
private theorem n7964_0_0j4 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7964_valid endpointValue7965_valid endpointPass7964_4
private theorem n7964_0_0j10 : SpanFeatureComponent (atomOwner ⟨7964,by decide⟩) 132 (⟨17430301,26214400,by decide,by decide⟩ : ℚ) (⟨58828231,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7964_valid endpointValue7965_valid endpointPass7964_10
theorem atomReplay7964 : Numerics.SpanFeatureBounds (atomOwner ⟨7964,by decide⟩) (atomSpan ⟨7964,by decide⟩) (atomLeft ⟨7964,by decide⟩) (atomRight ⟨7964,by decide⟩) := by
  have hs : atomSpan ⟨7964,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7964,by decide⟩ = (⟨17430301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7964,by decide⟩ = (⟨58828231,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7964_0_0j0
  · exact n7964_0_0j1
  · exact n7964_0_0j2
  · exact n7964_0_0j3
  · exact n7964_0_0j4
  · exact n7964_0_0j5
  · exact n7964_0_0j6
  · exact n7964_0_0j7
  · exact n7964_0_0j8
  · exact n7964_0_0j9
  · exact n7964_0_0j10
private theorem n7965_0_0j0 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7965_0_0v (by simp) n7965_0_0t0
private theorem n7965_0_0j1 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7965_0_0v (by simp) n7965_0_0t1
private theorem n7965_0_0j2 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7965_0_0v (by simp) n7965_0_0t2
private theorem n7965_0_0j3 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7965_0_0v (by simp) n7965_0_0t3
private theorem n7965_0_0j5 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7965_0_0v (by simp) n7965_0_0t5
private theorem n7965_0_0j6 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7965_0_0v (fun _ => activeSpan132) n7965_0_0t6
private theorem n7965_0_0j7 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7965_0_0v (by simp) n7965_0_0t7
private theorem n7965_0_0j8 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7965_0_0v (by simp) n7965_0_0t8
private theorem n7965_0_0j9 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7965_0_0v (by simp) n7965_0_0t9
private theorem n7965_0_0j4 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7965_valid endpointValue7966_valid endpointPass7965_4
private theorem n7965_0_0j10 : SpanFeatureComponent (atomOwner ⟨7965,by decide⟩) 132 (⟨58828231,88473600,by decide,by decide⟩ : ℚ) (⟨470633077,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7965_valid endpointValue7966_valid endpointPass7965_10
theorem atomReplay7965 : Numerics.SpanFeatureBounds (atomOwner ⟨7965,by decide⟩) (atomSpan ⟨7965,by decide⟩) (atomLeft ⟨7965,by decide⟩) (atomRight ⟨7965,by decide⟩) := by
  have hs : atomSpan ⟨7965,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7965,by decide⟩ = (⟨58828231,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7965,by decide⟩ = (⟨470633077,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7965_0_0j0
  · exact n7965_0_0j1
  · exact n7965_0_0j2
  · exact n7965_0_0j3
  · exact n7965_0_0j4
  · exact n7965_0_0j5
  · exact n7965_0_0j6
  · exact n7965_0_0j7
  · exact n7965_0_0j8
  · exact n7965_0_0j9
  · exact n7965_0_0j10
private theorem n7966_0_0j0 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7966_0_0v (by simp) n7966_0_0t0
private theorem n7966_0_0j1 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7966_0_0v (by simp) n7966_0_0t1
private theorem n7966_0_0j2 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7966_0_0v (by simp) n7966_0_0t2
private theorem n7966_0_0j3 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7966_0_0v (by simp) n7966_0_0t3
private theorem n7966_0_0j5 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7966_0_0v (by simp) n7966_0_0t5
private theorem n7966_0_0j6 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7966_0_0v (fun _ => activeSpan132) n7966_0_0t6
private theorem n7966_0_0j7 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7966_0_0v (by simp) n7966_0_0t7
private theorem n7966_0_0j8 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7966_0_0v (by simp) n7966_0_0t8
private theorem n7966_0_0j9 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7966_0_0v (by simp) n7966_0_0t9
private theorem n7966_0_0j4 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7966_valid endpointValue7967_valid endpointPass7966_4
private theorem n7966_0_0j10 : SpanFeatureComponent (atomOwner ⟨7966,by decide⟩) 132 (⟨470633077,707788800,by decide,by decide⟩ : ℚ) (⟨272361,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7966_valid endpointValue7967_valid endpointPass7966_10
theorem atomReplay7966 : Numerics.SpanFeatureBounds (atomOwner ⟨7966,by decide⟩) (atomSpan ⟨7966,by decide⟩) (atomLeft ⟨7966,by decide⟩) (atomRight ⟨7966,by decide⟩) := by
  have hs : atomSpan ⟨7966,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7966,by decide⟩ = (⟨470633077,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7966,by decide⟩ = (⟨272361,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7966_0_0j0
  · exact n7966_0_0j1
  · exact n7966_0_0j2
  · exact n7966_0_0j3
  · exact n7966_0_0j4
  · exact n7966_0_0j5
  · exact n7966_0_0j6
  · exact n7966_0_0j7
  · exact n7966_0_0j8
  · exact n7966_0_0j9
  · exact n7966_0_0j10
private theorem n7967_0_0j0 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7967_0_0v (by simp) n7967_0_0t0
private theorem n7967_0_0j1 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7967_0_0v (by simp) n7967_0_0t1
private theorem n7967_0_0j2 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7967_0_0v (by simp) n7967_0_0t2
private theorem n7967_0_0j3 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7967_0_0v (by simp) n7967_0_0t3
private theorem n7967_0_0j5 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7967_0_0v (by simp) n7967_0_0t5
private theorem n7967_0_0j6 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7967_0_0v (fun _ => activeSpan132) n7967_0_0t6
private theorem n7967_0_0j7 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7967_0_0v (by simp) n7967_0_0t7
private theorem n7967_0_0j8 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7967_0_0v (by simp) n7967_0_0t8
private theorem n7967_0_0j9 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7967_0_0v (by simp) n7967_0_0t9
private theorem n7967_0_0j4 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7967_valid endpointValue7968_valid endpointPass7967_4
private theorem n7967_0_0j10 : SpanFeatureComponent (atomOwner ⟨7967,by decide⟩) 132 (⟨272361,409600,by decide,by decide⟩ : ℚ) (⟨94129207,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7967_valid endpointValue7968_valid endpointPass7967_10
theorem atomReplay7967 : Numerics.SpanFeatureBounds (atomOwner ⟨7967,by decide⟩) (atomSpan ⟨7967,by decide⟩) (atomLeft ⟨7967,by decide⟩) (atomRight ⟨7967,by decide⟩) := by
  have hs : atomSpan ⟨7967,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7967,by decide⟩ = (⟨272361,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7967,by decide⟩ = (⟨94129207,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7967_0_0j0
  · exact n7967_0_0j1
  · exact n7967_0_0j2
  · exact n7967_0_0j3
  · exact n7967_0_0j4
  · exact n7967_0_0j5
  · exact n7967_0_0j6
  · exact n7967_0_0j7
  · exact n7967_0_0j8
  · exact n7967_0_0j9
  · exact n7967_0_0j10

theorem replayPart248 : CoversIndices AtomReplayed 7936 7968 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7936 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7936
  · intro h
    exact atomReplay7937
  · intro h
    exact atomReplay7938
  · intro h
    exact atomReplay7939
  · intro h
    exact atomReplay7940
  · intro h
    exact atomReplay7941
  · intro h
    exact atomReplay7942
  · intro h
    exact atomReplay7943
  · intro h
    exact atomReplay7944
  · intro h
    exact atomReplay7945
  · intro h
    exact atomReplay7946
  · intro h
    exact atomReplay7947
  · intro h
    exact atomReplay7948
  · intro h
    exact atomReplay7949
  · intro h
    exact atomReplay7950
  · intro h
    exact atomReplay7951
  · intro h
    exact atomReplay7952
  · intro h
    exact atomReplay7953
  · intro h
    exact atomReplay7954
  · intro h
    exact atomReplay7955
  · intro h
    exact atomReplay7956
  · intro h
    exact atomReplay7957
  · intro h
    exact atomReplay7958
  · intro h
    exact atomReplay7959
  · intro h
    exact atomReplay7960
  · intro h
    exact atomReplay7961
  · intro h
    exact atomReplay7962
  · intro h
    exact atomReplay7963
  · intro h
    exact atomReplay7964
  · intro h
    exact atomReplay7965
  · intro h
    exact atomReplay7966
  · intro h
    exact atomReplay7967
end Frankl.CertificateFeature
